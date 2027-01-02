module

public import EthLib.Base.Proofs.Except
public import EthLib.Base.Proofs.List
public import EthLib.Networking.Libp2p.Tls
public import EthLib.Networking.Proofs.Libp2p.PeerId
public import EthLib.Serialization.Proofs.Der
import EthLib.Base.Proofs.ByteList
import EthLib.Cryptography.Proofs.Secp256r1.Encoding
public import EthLib.Base.Except
import EthLib.Base.Proofs.CodeInjective

/-!
# Certificate authentication checks

These theorems describe the checks that a successful libp2p TLS authentication passes.

They also describe the readers of certificate times, validity, extensions and P-256 keys.
-/

@[expose] public section

namespace EthLib.Networking.Proofs.Libp2p.Tls

open EthLib.Networking.Libp2p.Tls
open EthLib.Base
open EthLib.Serialization

/-- A certificate chain with two or more entries is rejected. -/
theorem authenticate_single (policy : Policy) (now : Nat) (first second : ByteArray)
    (rest : List ByteArray) :
    authenticate policy now (first :: second :: rest) = .error (.chain (rest.length + 2)) :=
  rfl

/-- An empty certificate chain is rejected. -/
theorem authenticate_empty (policy : Policy) (now : Nat) :
    authenticate policy now [] = .error (.chain 0) := rfl

/-- Success requires exactly one parsed certificate and successful checks on that certificate. -/
theorem authenticate_ok_iff {policy : Policy} {now : Nat} {chain : List ByteArray}
    {peer : AuthenticatedPeer} : authenticate policy now chain = .ok peer ↔
    ∃ bytes certificate, chain = [bytes] ∧ readCertificate bytes = .ok certificate ∧
      authenticateCertificate policy now certificate = .ok peer := by
  cases chain with
  | nil => simp [authenticate]
  | cons first rest =>
    cases rest with
    | nil => simp [authenticate, bind_ok_iff]
    | cons second tail => simp [authenticate]

/-- Authentication succeeds exactly when every check passes. -/
theorem authenticateCertificate_ok_iff
    -- The policy, the certificate and the peer are any, and `now` is the current time.
    {policy : Policy} {now : Nat}
    {certificate : Certificate} {peer : AuthenticatedPeer} :
    -- Authentication of the certificate at time `now` returns `peer`.
    authenticateCertificate policy now certificate = .ok peer ↔
    -- The time is at or after the start of the validity period.
    certificate.notBefore ≤ Int.ofNat now ∧
    -- The time is at or before the end of the validity period.
    Int.ofNat now ≤ certificate.notAfter ∧
    -- The policy accepts unique identifiers, or the certificate holds neither of them.
    (policy.rejectUniqueIds = false ∨
      (certificate.issuerUniqueId = false ∧ certificate.subjectUniqueId = false)) ∧
    -- The policy enables P-256 with SHA-256 for the self-signature.
    (.p256Sha256 ∈ policy.certificateAlgorithms ∧
      -- The signature algorithm is ecdsa-with-SHA256.
      certificate.signatureAlgorithm = ecdsaSha256Oid ∧
      -- The signature algorithm has no parameters.
      certificate.signatureParameters.isEmpty = true) ∧
    -- The self-signature over the signed part verifies under the certificate's own P-256 key.
    verifyP256 certificate.spki certificate.tbs certificate.signature = true ∧
    -- Only the libp2p extension may be critical, and exactly one gives a host key and a signature.
    ∃ key signature id, signedKey certificate = .ok (key, signature) ∧
      -- The host check of that key and signature over the public key info gives the ID `id`.
      authenticateHost policy certificate.spki key signature = .ok id ∧
      -- The peer is that ID with the certificate.
      ⟨id, certificate⟩ = peer := by
  simp [authenticateCertificate, bind_ok_iff, ensure_ok_iff, pure, Except.pure,
    and_assoc]

/-- A time outside the certificate's closed validity interval fails the certificate checks. -/
theorem authenticateCertificate_validity (policy : Policy) (now : Nat) (certificate : Certificate)
    (outside : Int.ofNat now < certificate.notBefore ∨ certificate.notAfter < Int.ofNat now) :
    authenticateCertificate policy now certificate =
      .error (.validity now certificate.notBefore certificate.notAfter) := by
  have invalid : ¬(certificate.notBefore ≤ (now : Int) ∧
      (now : Int) ≤ certificate.notAfter) := by
    simp only [Int.ofNat_eq_natCast] at outside
    omega
  simp [authenticateCertificate, ensure, invalid, bind, Except.bind]

/-- A certificate read at a time outside its closed validity interval is rejected. -/
theorem authenticate_validity (policy : Policy) (now : Nat) (bytes : ByteArray)
    (certificate : Certificate) (parsed : readCertificate bytes = .ok certificate)
    (outside : Int.ofNat now < certificate.notBefore ∨ certificate.notAfter < Int.ofNat now) :
    authenticate policy now [bytes] =
      .error (.validity now certificate.notBefore certificate.notAfter) := by
  simp [authenticate, parsed, bind, Except.bind,
    authenticateCertificate_validity policy now certificate outside]

/-- A certificate without the libp2p extension yields no signed host key. -/
theorem signedKey_missing {pair : ByteArray × ByteArray} (certificate : Certificate)
    (missing : certificate.extensions.filter (fun ext => ext.oid == libp2pOid) = []) :
    signedKey certificate ≠ .ok pair := by
  intro h
  unfold signedKey at h
  cases hc : certificate.extensions.all (fun ext => !ext.critical || ext.oid == libp2pOid) <;>
    simp [hc, ensure, missing, bind, Except.bind] at h

/-- A critical extension other than the libp2p one is rejected. -/
theorem signedKey_critical (certificate : Certificate) (ext : Extension)
    (mem : ext ∈ certificate.extensions) (critical : ext.critical = true)
    (other : (ext.oid == libp2pOid) = false) :
    signedKey certificate = .error (.criticalExtension (criticalOid certificate.extensions)) := by
  have unknown :
      certificate.extensions.all (fun ext => !ext.critical || ext.oid == libp2pOid) = false := by
    rw [Bool.eq_false_iff]
    intro h
    have := List.all_eq_true.mp h ext mem
    simp [critical, other] at this
  simp [signedKey, ensure, unknown, bind, Except.bind]

/-- A certificate without the libp2p extension is rejected. -/
theorem authenticate_extension {policy : Policy} {now : Nat} {bytes : ByteArray}
    {certificate : Certificate} {peer : AuthenticatedPeer}
    (parsed : readCertificate bytes = .ok certificate)
    (missing : certificate.extensions.filter (fun ext => ext.oid == libp2pOid) = []) :
    authenticate policy now [bytes] ≠ .ok peer := by
  intro h
  obtain ⟨b, c, hc, hp, hok⟩ := authenticate_ok_iff.mp h
  simp only [List.cons.injEq, and_true] at hc
  subst hc
  rw [parsed] at hp
  cases hp
  obtain ⟨_, _, _, _, _, _, _, _, hs, _⟩ := authenticateCertificate_ok_iff.mp hok
  exact signedKey_missing _ missing hs

/-- A certificate with a critical extension other than the libp2p one is rejected. -/
theorem authenticate_critical {policy : Policy} {now : Nat} {bytes : ByteArray}
    {certificate : Certificate} {peer : AuthenticatedPeer}
    (parsed : readCertificate bytes = .ok certificate) (ext : Extension)
    (mem : ext ∈ certificate.extensions) (critical : ext.critical = true)
    (other : (ext.oid == libp2pOid) = false) :
    authenticate policy now [bytes] ≠ .ok peer := by
  intro h
  obtain ⟨b, c, hc, hp, hok⟩ := authenticate_ok_iff.mp h
  simp only [List.cons.injEq, and_true] at hc
  subst hc
  rw [parsed] at hp
  cases hp
  obtain ⟨_, _, _, _, _, _, _, _, hs, _⟩ := authenticateCertificate_ok_iff.mp hok
  rw [signedKey_critical _ ext mem critical other] at hs
  cases hs

/-- A successful host check returns the peer ID of a host key that signed the certificate key.

A secp256k1 key gives the identity peer ID of its point.

A P-256 key gives the SHA-256 peer ID of its protobuf.

Either way the host signature verifies over the handshake prefix and the certificate's SPKI. -/
theorem authenticateHost_ok {policy : Policy} {spki key signature id : ByteArray}
    (success : authenticateHost policy spki key signature = .ok id) :
    (.secp256k1 ∈ policy.hostAlgorithms ∧ ∃ point, key = Libp2p.encodePublicKey point ∧
      Libp2p.verify key (hostMessage spki) signature = true ∧ id = Libp2p.peerId point) ∨
    (.p256 ∈ policy.hostAlgorithms ∧ ∃ hostSpki, key = ⟨#[8, 3, 18, 91]⟩ ++ hostSpki ∧
      verifyP256 hostSpki (hostMessage spki) signature = true ∧
      id = ⟨#[0x12, 0x20]⟩ ++ EthLib.Cryptography.Hash.Sha256.hash key) := by
  unfold authenticateHost at success
  split at success
  · simp only [bind_ok_iff, ensure_ok_iff] at success
    obtain ⟨_, allowed, point, decoded, _, verified, same⟩ := success
    refine .inl ⟨allowed, point, ?_, verified, ?_⟩
    · cases hd : Libp2p.decodePublicKey key <;> simp [hd, Except.mapError] at decoded
      subst point
      exact (PeerId.encodePublicKey_of_decodePublicKey hd).symm
    · simpa [pure, Except.pure] using same.symm
  · rename_i bytes heq
    simp only [bind_ok_iff, ensure_ok_iff] at success
    obtain ⟨_, allowed, _, _, _, _, _, verified, same⟩ := success
    refine .inr ⟨allowed, ⟨bytes.toArray⟩, ?_, verified, ?_⟩
    · cases key with
      | mk data =>
        have hdata : data = (8 :: 3 :: 18 :: 91 :: bytes).toArray := by
          rw [← heq]
        subst hdata
        rfl
    · simpa [pure, Except.pure] using same.symm
  all_goals simp [throw, throwThe, MonadExceptOf.throw] at success

/-- Authentication returns the peer ID of the host key in the certificate's libp2p extension. -/
theorem authenticate_peerId
    -- The policy, the chain and the peer are any, and `now` is the current time.
    {policy : Policy} {now : Nat} {chain : List ByteArray}
    {peer : AuthenticatedPeer}
    -- Authentication of the chain at time `now` returns `peer`.
    (success : authenticate policy now chain = .ok peer) :
    -- Some certificate bytes, a host key and a signature satisfy the facts below.
    ∃ bytes key signature,
      -- The chain is exactly those bytes.
      chain = [bytes] ∧
      -- The bytes read as the certificate of the peer.
      readCertificate bytes = .ok peer.certificate ∧
      -- The libp2p extension of that certificate gives the host key and the signature.
      signedKey peer.certificate = .ok (key, signature) ∧
      -- The policy enables secp256k1 host keys.
      ((.secp256k1 ∈ policy.hostAlgorithms ∧
        -- The host key is the encoding of a secp256k1 point.
        ∃ point, key = Libp2p.encodePublicKey point ∧
        -- The host key signed the handshake prefix, then the certificate's encoded key info.
        Libp2p.verify key (hostMessage peer.certificate.spki) signature = true ∧
        -- The peer ID is the ID of that point.
        peer.peerId = Libp2p.peerId point) ∨
      -- Or the policy enables P-256 host keys.
      (.p256 ∈ policy.hostAlgorithms ∧
        -- The host key is the protobuf header of a 91-byte ECDSA key, then a host key info.
        ∃ hostSpki, key = ⟨#[8, 3, 18, 91]⟩ ++ hostSpki ∧
        -- That key signed the handshake prefix, then the certificate's encoded key info.
        verifyP256 hostSpki (hostMessage peer.certificate.spki) signature = true ∧
        -- The peer ID is the SHA-256 multihash of the encoded host key.
        peer.peerId = ⟨#[0x12, 0x20]⟩ ++ EthLib.Cryptography.Hash.Sha256.hash key)) := by
  obtain ⟨bytes, certificate, singleton, parsed, checked⟩ := authenticate_ok_iff.mp success
  obtain ⟨_, _, _, _, _, key, signature, id, extension, identity, same⟩ :=
    authenticateCertificate_ok_iff.mp checked
  subst peer
  exact ⟨bytes, key, signature, singleton, parsed, extension, authenticateHost_ok identity⟩

/-- A successful dialer authenticates exactly the peer ID it expected. -/
theorem authenticatePeer_peerId {policy : Policy} {now : Nat} {expected : ByteArray}
    {chain : List ByteArray} {peer : AuthenticatedPeer}
    (success : authenticatePeer policy now expected chain = .ok peer) :
    peer.peerId = expected := by
  simp only [authenticatePeer, bind_ok_iff, ensure_ok_iff] at success
  obtain ⟨remote, _, checked⟩ := success
  simp only [pure, Except.pure, Except.ok.injEq] at checked
  obtain ⟨_, sameId, samePeer⟩ := checked
  subst peer
  exact sameId

/-- A dialer succeeds exactly when authentication succeeds with the peer ID it expected. -/
theorem authenticatePeer_eq_ok_iff {policy : Policy} {now : Nat} {expected : ByteArray}
    {chain : List ByteArray} {peer : AuthenticatedPeer} :
    authenticatePeer policy now expected chain = .ok peer ↔
      authenticate policy now chain = .ok peer ∧ peer.peerId = expected := by
  constructor
  · intro success
    refine ⟨?_, authenticatePeer_peerId success⟩
    simp only [authenticatePeer, bind_ok_iff, ensure_ok_iff] at success
    obtain ⟨remote, authenticated, checked⟩ := success
    simp only [pure, Except.pure, Except.ok.injEq] at checked
    obtain ⟨_, _, samePeer⟩ := checked
    subst peer
    exact authenticated
  · rintro ⟨authenticated, sameId⟩
    simp [authenticatePeer, authenticated, sameId, ensure, bind, Except.bind, pure, Except.pure]

/-- The `width` ASCII decimal digits of `n`, most significant first. -/
def decimalBytes : Nat → Nat → List UInt8
  | 0, _ => []
  | width + 1, n => decimalBytes width (n / 10) ++ [UInt8.ofNat (48 + n % 10)]

/-- The decimal digits of a number at a given width are that many bytes. -/
theorem decimalBytes_length (width n : Nat) : (decimalBytes width n).length = width := by
  induction width generalizing n with
  | zero => rfl
  | succ width ih => simp [decimalBytes, ih]

/-- A byte string reads as `n` exactly when it is the digits of `n` at its length.

The number `n` then fits in those digits. -/
theorem decimal_eq_ok_iff {bytes : List UInt8} {n : Nat} :
    decimal bytes = .ok n ↔ bytes = decimalBytes bytes.length n ∧ n < 10 ^ bytes.length := by
  obtain ⟨r, rfl⟩ : ∃ r, bytes = r.reverse := ⟨bytes.reverse, by simp⟩
  induction r generalizing n with
  | nil =>
    simp only [decimal, List.reverse_nil, List.foldlM_nil, pure, Except.pure, Except.ok.injEq,
      List.length_nil, decimalBytes, Nat.pow_zero, true_and]
    omega
  | cons b r ih =>
    simp only [List.reverse_cons]
    generalize r.reverse = l at ih ⊢
    simp only [decimal, List.foldlM_append, List.foldlM_cons, List.foldlM_nil, bind_ok_iff,
      ensure_ok_iff, pure, Except.pure, Except.ok.injEq] at ih ⊢
    simp only [List.length_append, List.length_singleton, decimalBytes]
    constructor
    · rintro ⟨k, hk, m, ⟨_, ⟨hb1, hb2⟩, rfl⟩, rfl⟩
      obtain ⟨hl, hlt⟩ := ih.mp hk
      have hq : (k * 10 + (b.toNat - 48)) / 10 = k := by omega
      have hr : (k * 10 + (b.toNat - 48)) % 10 = b.toNat - 48 := by omega
      refine ⟨?_, ?_⟩
      · rw [hq, hr, ← hl]
        congr
        apply UInt8.toNat_inj.mp
        have : (UInt8.ofNat (48 + (b.toNat - 48))).toNat = (48 + (b.toNat - 48)) % 256 := by
          simp
        omega
      · rw [Nat.pow_succ]
        omega
    · rintro ⟨he, hlt⟩
      obtain ⟨hl, hbe⟩ := List.append_inj he (by simp [decimalBytes_length])
      simp only [List.cons.injEq, and_true] at hbe
      have hlt' : n / 10 < 10 ^ l.length := by
        rw [Nat.pow_succ] at hlt
        omega
      have hbn : b.toNat = 48 + n % 10 := by
        have : (UInt8.ofNat (48 + n % 10)).toNat = (48 + n % 10) % 256 := by simp
        rw [hbe]
        omega
      exact ⟨n / 10, ih.mpr ⟨hl, hlt'⟩, n, ⟨(), ⟨by omega, by omega⟩, by omega⟩, rfl⟩

/-- The number of days of a year of the proleptic Gregorian calendar. -/
def daysInYear (year : Nat) : Nat :=
  if year % 4 = 0 ∧ (year % 100 ≠ 0 ∨ year % 400 = 0) then 366 else 365

/-- The lengths of the twelve months of a year, from January. -/
def monthLengths (year : Nat) : List Nat :=
  [31, if daysInYear year = 366 then 29 else 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31]

/-- The number of days from 1970-01-01 to January 1 of a year, negative before 1970. -/
def yearStart (year : Nat) : Int :=
  if 1970 ≤ year then ((List.range (year - 1970)).map (fun i => (daysInYear (1970 + i) : Int))).sum
  else -((List.range (1970 - year)).map (fun i => (daysInYear (year + i) : Int))).sum

/-- January 1 of the next year comes one year length later. -/
private theorem yearStart_succ (year : Nat) :
    yearStart (year + 1) = yearStart year + daysInYear year := by
  unfold yearStart
  by_cases h : 1970 ≤ year
  · simp only [show 1970 ≤ year + 1 by omega, h, ↓reduceIte]
    rw [show year + 1 - 1970 = (year - 1970) + 1 by omega,
      List.range_succ, List.map_append, List.sum_append]
    simp [show 1970 + (year - 1970) = year by omega]
  · simp only [h, ↓reduceIte]
    rw [show 1970 - year = (1970 - (year + 1)) + 1 by omega, List.range_succ_eq_map,
      List.map_cons, List.sum_cons, List.map_map]
    by_cases h' : 1970 ≤ year + 1
    · simp only [h', ↓reduceIte]
      rw [show year + 1 - 1970 = 0 by omega,
        show 1970 - (year + 1) = 0 by omega]
      simp only [List.range_zero, List.map_nil, List.sum_nil, Nat.add_zero]
      omega
    · simp only [h', ↓reduceIte]
      have hf : ((fun i => (daysInYear (year + i) : Int)) ∘ Nat.succ) =
          fun i => (daysInYear (year + 1 + i) : Int) := by
        funext i
        simp [Nat.add_assoc, Nat.add_comm 1 i]
      simp only [hf, Nat.add_zero]
      omega

/-- The closed form of the days in years 1 to `x` grows by the length of year `x + 1`. -/
private theorem daysBefore_succ (x : Nat) :
    365 * (x + 1) + (x + 1) / 4 - (x + 1) / 100 + (x + 1) / 400 =
      365 * x + x / 4 - x / 100 + x / 400 + daysInYear (x + 1) := by
  simp only [Nat.succ_div, Nat.dvd_iff_mod_eq_zero]
  have a : x / 100 ≤ x / 4 := Nat.div_le_div_left (by omega) (by omega)
  unfold daysInYear
  generalize x / 4 = p at *
  generalize x / 100 = q at *
  generalize x / 400 = r at *
  split <;> split <;> split <;> split <;> omega

/-- January 1 of year `x + 1` is the closed form of the days before it, less those before 1970. -/
theorem yearStart_eq (x : Nat) :
    yearStart (x + 1) = ((365 * x + x / 4 - x / 100 + x / 400 : Nat) : Int) - 719162 := by
  -- The difference of the two sides does not change from one year to the next.
  have same : ∀ x, yearStart (x + 1) - ((365 * x + x / 4 - x / 100 + x / 400 : Nat) : Int) =
      yearStart 1 := by
    intro x
    induction x with
    | zero => simp
    | succ x ih =>
      rw [yearStart_succ (x + 1), daysBefore_succ, Int.natCast_add, ← ih]
      omega
  -- In 1970 both sides are zero.
  have epoch : yearStart (1969 + 1) = 0 := by simp [yearStart]
  have := same 1969
  rw [epoch] at this
  have := same x
  omega

/-- The bytes of a certificate time after its year.

They are two decimal digits each of month, day, hour, minute and second, then `Z` (byte 90). -/
def timeBytes (month day hour minute second : Nat) : List UInt8 :=
  decimalBytes 2 month ++ decimalBytes 2 day ++ decimalBytes 2 hour ++ decimalBytes 2 minute ++
    decimalBytes 2 second ++ [90]

/-- The number of days from 1970-01-01 to a date, negative before it. -/
def dayNumber (year month day : Nat) : Int :=
  yearStart year + (((monthLengths year).take (month - 1)).sum : Int) + day - 1

/-- The fields of a time read as numbers exactly when the bytes are their digits and `Z`. -/
private theorem timeFields_iff
    -- `width` is the width of the year, and `bytes` are the bytes of the time.
    {width : Nat} {bytes : List UInt8}
    -- The bytes hold `width` year bytes and 11 more.
    (length : bytes.length = width + 11)
    -- `raw` is the year as read, and the others are the month, day, hour, minute and second.
    {raw month day hour minute second : Nat} :
    -- The last byte is `Z` (byte 90).
    (bytes.getLast? = some 90 ∧
      -- The first `width` bytes read as the decimal number `raw`.
      decimal (bytes.take width) = .ok raw ∧
      -- The next two bytes read as the month.
      decimal ((bytes.drop width).take 2) = .ok month ∧
      -- The two bytes after them read as the day.
      decimal (((bytes.drop width).drop 2).take 2) = .ok day ∧
      -- The next two bytes read as the hour.
      decimal (((bytes.drop width).drop 4).take 2) = .ok hour ∧
      -- The next two bytes read as the minute.
      decimal (((bytes.drop width).drop 6).take 2) = .ok minute ∧
      -- The next two bytes read as the second.
      decimal (((bytes.drop width).drop 8).take 2) = .ok second) ↔
    -- The bytes are the `width` digits of `raw`, then the digits of the time and `Z`.
    bytes = decimalBytes width raw ++ timeBytes month day hour minute second ∧
      -- The year fits in its `width` digits.
      raw < 10 ^ width ∧
      -- The month fits in its two digits.
      month < 100 ∧
      -- The day fits in its two digits.
      day < 100 ∧
      -- The hour fits in its two digits.
      hour < 100 ∧
      -- The minute fits in its two digits.
      minute < 100 ∧
      -- The second fits in its two digits.
      second < 100 := by
  obtain ⟨A, R, rfl, hA, hR⟩ : ∃ A R, bytes = A ++ R ∧ A.length = width ∧ R.length = 11 :=
    ⟨bytes.take width, bytes.drop width, (List.take_append_drop _ _).symm,
      by simp [length], by simp [length]⟩
  have hd : (A ++ R).drop width = R := by simp [← hA]
  have ht : (A ++ R).take width = A := by simp [← hA]
  have split : A ++ R = decimalBytes width raw ++ timeBytes month day hour minute second ↔
      A = decimalBytes width raw ∧ R = timeBytes month day hour minute second :=
    ⟨fun h => List.append_inj h (by simp [hA, decimalBytes_length]),
      fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩
  rw [hd, ht, split, decimal_eq_ok_iff, hA]
  match R, hR with
  | [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10], _ =>
    simp only [decimal_eq_ok_iff, List.drop_succ_cons, List.drop_zero, List.take_succ_cons,
      List.take_zero, List.length_cons, List.length_nil, List.getLast?_append, timeBytes,
      decimalBytes, List.nil_append, List.cons_append, List.cons.injEq, List.getLast?_cons_cons,
      List.getLast?_singleton, Option.some_or, Option.some.injEq, and_true, Nat.zero_add,
      show 10 ^ (1 + 1) = 100 from rfl]
    constructor
    · rintro ⟨h10, ⟨hA, hraw⟩, ⟨⟨h0, h1⟩, hm⟩, ⟨⟨h2, h3⟩, hd⟩, ⟨⟨h4, h5⟩, hh⟩, ⟨⟨h6, h7⟩, hi⟩,
        ⟨h8, h9⟩, hs⟩
      exact ⟨⟨hA, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩, hraw, hm, hd, hh, hi, hs⟩
    · rintro ⟨⟨hA, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩, hraw, hm, hd, hh, hi, hs⟩
      exact ⟨h10, ⟨hA, hraw⟩, ⟨⟨h0, h1⟩, hm⟩, ⟨⟨h2, h3⟩, hd⟩, ⟨⟨h4, h5⟩, hh⟩, ⟨⟨h6, h7⟩, hi⟩,
        ⟨h8, h9⟩, hs⟩

/-- The leap-year rule of the time reader gives exactly the years of 366 days. -/
private theorem leapYear_iff (year : Nat) : leapYear year = true ↔ daysInYear year = 366 := by
  unfold leapYear daysInYear
  split <;> simp_all

/-- For a month from 1 to 12, the reader's month length is its entry in the year's list.

The lengths of the earlier months also sum to the same total. -/
private theorem monthDays_eq {year month : Nat} (low : 1 ≤ month) (high : month ≤ 12) :
    monthDays year month = (monthLengths year).getD (month - 1) 0 ∧
      ((List.range (month - 1)).map (fun m => monthDays year (m + 1))).sum =
        ((monthLengths year).take (month - 1)).sum := by
  have leap := leapYear_iff year
  rcases (by omega : month = 1 ∨ month = 2 ∨ month = 3 ∨ month = 4 ∨ month = 5 ∨ month = 6 ∨
    month = 7 ∨ month = 8 ∨ month = 9 ∨ month = 10 ∨ month = 11 ∨ month = 12) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals by_cases hy : daysInYear year = 366 <;>
    simp [monthDays, monthLengths, List.range_succ, hy, leap]

/-- The reader's closed form is 86400 seconds per day of the model, plus the time of day. -/
private theorem timeSeconds_eq {year month day hour minute second : Nat} (positive : 0 < year)
    (low : 1 ≤ month) (high : month ≤ 12) (first : 1 ≤ day) :
    (Int.ofNat (365 * (year - 1) + (year - 1) / 4 - (year - 1) / 100 + (year - 1) / 400 +
      ((List.range (month - 1)).map (fun m => monthDays year (m + 1))).sum + day - 1) - 719162) *
        86400 + Int.ofNat (hour * 3600 + minute * 60 + second) =
      86400 * dayNumber year month day + 3600 * hour + 60 * minute + second := by
  obtain ⟨x, rfl⟩ : ∃ x, year = x + 1 := ⟨year - 1, by omega⟩
  rw [(monthDays_eq low high).2]
  unfold dayNumber
  rw [yearStart_eq, Nat.add_sub_cancel]
  simp only [Int.ofNat_eq_natCast]
  generalize 365 * x + x / 4 - x / 100 + x / 400 = A
  generalize ((monthLengths (x + 1)).take (month - 1)).sum = M
  omega

/-- No month of the time reader is longer than 31 days. -/
private theorem monthDays_le (year month : Nat) : monthDays year month ≤ 31 := by
  unfold monthDays
  split
  · split <;> omega
  · split <;> omega

/-- A certificate time reads as `t` exactly when it writes a valid date in a form of RFC 5280. -/
theorem readTime_eq_ok_iff {value : Der.Value} {t : Int} :
    -- Reading the value returns `t`, for some date and time of day.
    readTime value = .ok t ↔ ∃ year month day hour minute second,
      -- The value has the tag 23 of a UTCTime (RFC 5280 §4.1.2.5.1).
      ((value.tag = 0x17 ∧
          -- Its year is from 1950 to 2049.
          1950 ≤ year ∧ year < 2050 ∧
          -- Its content is the last two digits of the year, the time digits and `Z` (byte 90).
          value.content.data.toList =
            decimalBytes 2 (year % 100) ++ timeBytes month day hour minute second) ∨
        -- Or the value has the tag 24 of a GeneralizedTime (RFC 5280 §4.1.2.5.2).
        (value.tag = 0x18 ∧
          -- Its year is from 1 to 9999, so years before 2050, which need UTCTime, are taken too.
          0 < year ∧ year < 10000 ∧
          -- Its content is the four digits of the year, the time digits and `Z` (byte 90).
          value.content.data.toList =
            decimalBytes 4 year ++ timeBytes month day hour minute second)) ∧
      -- The month is from 1 to 12.
      1 ≤ month ∧ month ≤ 12 ∧
      -- The day is from 1 to the length of that month in that year.
      1 ≤ day ∧ day ≤ (monthLengths year).getD (month - 1) 0 ∧
      -- The hour is less than 24.
      hour < 24 ∧
      -- The minute is less than 60.
      minute < 60 ∧
      -- The second is less than 60, so no leap second, which RFC 5280 leaves open.
      second < 60 ∧
      -- `t` is 86400 times the signed proleptic Gregorian day count from 1970-01-01, plus the time.
      t = 86400 * dayNumber year month day + 3600 * hour + 60 * minute + second := by
  by_cases h17 : value.tag = 0x17
  · simp only [readTime, h17, bind_ok_iff, ensure_ok_iff, pure, Except.pure, Except.ok.injEq,
      ↓reduceIte, exists_eq_left', exists_const, true_and,
      show ((23 : UInt8) = 24) = False by decide,
      false_and, or_false]
    constructor
    · rintro ⟨⟨hlen, hlast⟩, raw, hraw, -, month, hm, day, hd, hour, hh, minute, hi, second, hs,
        ⟨m1, m12, d1, dle, h24, i60, s60⟩, rfl⟩
      obtain ⟨hbytes, hlt, -⟩ := (timeFields_iff hlen).mp ⟨hlast, hraw, hm, hd, hh, hi, hs⟩
      have hy : (if raw < 50 then 2000 + raw else 1900 + raw) % 100 = raw := by
        split <;> omega
      refine ⟨if raw < 50 then 2000 + raw else 1900 + raw, month, day, hour, minute, second,
        ⟨?_, ?_, ?_⟩, m1, m12, d1, ?_, h24, i60, s60,
        timeSeconds_eq (year := if raw < 50 then 2000 + raw else 1900 + raw) (by split <;> omega)
          m1 m12 d1⟩
      · split <;> omega
      · split <;> omega
      · rw [hy]
        exact hbytes
      · rw [← (monthDays_eq m1 m12).1]
        exact dle
    · rintro ⟨year, month, day, hour, minute, second, ⟨lo, hi, hbytes⟩, m1, m12, d1, dle, h24, i60,
        s60, rfl⟩
      have hlen : value.content.data.toList.length = 2 + 11 := by
        simp [hbytes, timeBytes, decimalBytes_length]
      have d31 : day ≤ 31 := by
        rw [← (monthDays_eq m1 m12).1] at dle
        exact Nat.le_trans dle (monthDays_le year month)
      obtain ⟨hlast, hraw, hm, hd, hh, hi, hs⟩ :=
        (timeFields_iff hlen).mpr
          ⟨hbytes, by omega, by omega, by omega, by omega, by omega, by omega⟩
      have hy : (if year % 100 < 50 then 2000 + year % 100 else 1900 + year % 100) = year := by
        split <;> omega
      refine ⟨⟨hlen, hlast⟩, year % 100, hraw, ?_⟩
      rw [hy]
      refine ⟨by omega, month, hm, day, hd, hour, hh, minute, hi,
        second, hs, ⟨m1, m12, d1, ?_, h24, i60, s60⟩, timeSeconds_eq (by omega) m1 m12 d1⟩
      rw [(monthDays_eq m1 m12).1]
      exact dle
  by_cases h18 : value.tag = 0x18
  · simp only [readTime, h18, bind_ok_iff, ensure_ok_iff, pure, Except.pure, Except.ok.injEq,
      ↓reduceIte, exists_eq_left', exists_const, true_and,
      show ((24 : UInt8) = 23) = False by decide, show ((4 : Nat) = 2) = False by decide,
      false_and, false_or]
    constructor
    · rintro ⟨⟨hlen, hlast⟩, year, hraw, pos, month, hm, day, hd, hour, hh, minute, hi, second, hs,
        ⟨m1, m12, d1, dle, h24, i60, s60⟩, rfl⟩
      obtain ⟨hbytes, hlt, -⟩ := (timeFields_iff hlen).mp ⟨hlast, hraw, hm, hd, hh, hi, hs⟩
      refine ⟨year, month, day, hour, minute, second, ⟨pos, hlt, hbytes⟩, m1, m12, d1, ?_, h24, i60,
        s60, timeSeconds_eq pos m1 m12 d1⟩
      rw [← (monthDays_eq m1 m12).1]
      exact dle
    · rintro ⟨year, month, day, hour, minute, second, ⟨pos, hi, hbytes⟩, m1, m12, d1, dle, h24, i60,
        s60, rfl⟩
      have hlen : value.content.data.toList.length = 4 + 11 := by
        simp [hbytes, timeBytes, decimalBytes_length]
      have d31 : day ≤ 31 := by
        rw [← (monthDays_eq m1 m12).1] at dle
        exact Nat.le_trans dle (monthDays_le year month)
      obtain ⟨hlast, hraw, hm, hd, hh, hi, hs⟩ :=
        (timeFields_iff hlen).mpr ⟨hbytes, hi, by omega, by omega, by omega, by omega, by omega⟩
      refine ⟨⟨hlen, hlast⟩, year, hraw, pos, month, hm, day, hd, hour, hh, minute, hi,
        second, hs, ⟨m1, m12, d1, ?_, h24, i60, s60⟩, timeSeconds_eq pos m1 m12 d1⟩
      rw [(monthDays_eq m1 m12).1]
      exact dle
  · simp only [readTime, h17, h18, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind,
      Except.bind, reduceCtorEq, false_iff, not_exists]
    rintro year month day hour minute second ⟨(⟨h, -⟩ | ⟨h, -⟩), -⟩ <;> contradiction

/-- A validity reads as its two endpoints exactly when it holds two times in order. -/
theorem readValidity_eq_ok_iff {value : Der.Value} {notBefore notAfter : Int} :
    readValidity value = .ok (notBefore, notAfter) ↔ ∃ first last,
      fields 0x30 value = .ok [first, last] ∧ readTime first = .ok notBefore ∧
        readTime last = .ok notAfter ∧ notBefore ≤ notAfter := by
  unfold readValidity
  rw [bind_ok_iff]
  constructor
  · rintro ⟨children, hc, h⟩
    rcases children with _ | ⟨first, _ | ⟨last, _ | ⟨other, rest⟩⟩⟩
    · simp [throw, throwThe, MonadExceptOf.throw] at h
    · simp [throw, throwThe, MonadExceptOf.throw] at h
    · simp only [bind_ok_iff, ensure_ok_iff, pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at h
      obtain ⟨a, ha, b, hb, _, hab, rfl, rfl⟩ := h
      exact ⟨first, last, hc, ha, hb, hab⟩
    · simp [throw, throwThe, MonadExceptOf.throw] at h
  · rintro ⟨first, last, hc, ha, hb, hab⟩
    refine ⟨[first, last], hc, ?_⟩
    simp [ha, hb, hab, ensure, bind, Except.bind, pure, Except.pure]

/-- A DER step lifted to the certificate boundary returns a value exactly when the step does. -/
private theorem liftDerError_ok_iff {α : Type} {x : Except Der.Error α} {a : α} :
    liftDerError x = .ok a ↔ x = .ok a :=
  mapError_ok_iff

/-- An extension reads exactly when it is a SEQUENCE of an OID, optional TRUE and OCTET STRING. -/
theorem readExtension_eq_ok_iff {value : Der.Value} {ext : Extension} :
    -- Reading the value returns `ext`, and the OID value reads as the OID content of `ext`.
    readExtension value = .ok ext ↔ ∃ oid data, Der.oid oid = .ok ext.oid ∧
      -- The data value is an OCTET STRING (tag 4).
      data.tag = 4 ∧
      -- Its content octets are the value of `ext`.
      data.content = ext.value ∧
      -- The value is a SEQUENCE of the OID and the data (RFC 5280 §4.1).
      ((fields 0x30 value = .ok [oid, data] ∧
        -- The critical flag of `ext` is then clear, its default FALSE.
        ext.critical = false) ∨
        -- Or the value is a SEQUENCE of the OID, a critical value and the data.
        ∃ critical, fields 0x30 value = .ok [oid, critical, data] ∧
          -- The critical value is a BOOLEAN (tag 1).
          critical.tag = 1 ∧
          -- It is TRUE, the one octet FF (X.690 §11.1), since DER omits FALSE (X.690 §11.5).
          critical.content.data.toList = [0xFF] ∧
          -- The critical flag of `ext` is set.
          ext.critical = true) := by
  unfold readExtension
  rw [bind_ok_iff]
  constructor
  · rintro ⟨children, hc, h⟩
    rcases children with _ | ⟨oid, _ | ⟨data, _ | ⟨last, _ | ⟨other, rest⟩⟩⟩⟩
    · simp [throw, throwThe, MonadExceptOf.throw] at h
    · simp [throw, throwThe, MonadExceptOf.throw] at h
    · simp only [bind_ok_iff, ensure_ok_iff, liftDerError_ok_iff, pure, Except.pure,
        Except.ok.injEq] at h
      obtain ⟨_, tag, o, ho, rfl⟩ := h
      exact ⟨oid, data, ho, tag, rfl, .inl ⟨hc, rfl⟩⟩
    · simp only [bind_ok_iff, ensure_ok_iff, liftDerError_ok_iff, pure, Except.pure,
        Except.ok.injEq] at h
      obtain ⟨_, tag, flag, hflag, _, rfl, o, ho, rfl⟩ := h
      obtain ⟨one, ff⟩ := Proofs.Der.boolean_ok_iff.mp hflag
      exact ⟨oid, last, ho, tag, rfl, .inr ⟨data, hc, one, by simpa using ff, rfl⟩⟩
    · simp [throw, throwThe, MonadExceptOf.throw] at h
  · rintro ⟨oid, data, ho, tag, hv, (⟨hc, hf⟩ | ⟨critical, hc, one, ff, hf⟩)⟩
    · refine ⟨[oid, data], hc, ?_⟩
      refine bind_unit_ok_iff.mpr ⟨ensure_ok_iff.mpr tag, ?_⟩
      refine bind_ok_iff.mpr ⟨_, liftDerError_ok_iff.mpr ho, ?_⟩
      -- The extension is its three fields.
      rw [hv, ← hf]
      rfl
    · refine ⟨[oid, critical, data], hc, ?_⟩
      have hb : Der.boolean critical = .ok true :=
        Proofs.Der.boolean_ok_iff.mpr ⟨one, by simpa using ff⟩
      refine bind_unit_ok_iff.mpr ⟨ensure_ok_iff.mpr tag, ?_⟩
      refine bind_ok_iff.mpr ⟨_, liftDerError_ok_iff.mpr hb, ?_⟩
      refine bind_unit_ok_iff.mpr ⟨ensure_ok_iff.mpr rfl, ?_⟩
      refine bind_ok_iff.mpr ⟨_, liftDerError_ok_iff.mpr ho, ?_⟩
      rw [hv, ← hf]
      rfl

/-- A Name reads exactly when it is a SEQUENCE of nonempty SETs, each in ascending DER order.

Each member of a SET is a SEQUENCE of an OBJECT IDENTIFIER and one valid DER value. -/
theorem readName_eq_ok_iff {value : Der.Value} :
    readName value = .ok () ↔ ∃ rdns, fields 0x30 value = .ok rdns ∧ ∀ rdn ∈ rdns,
      ∃ attributes, fields 0x31 rdn = .ok attributes ∧ attributes ≠ [] ∧
        (attributes.map (·.encoded.data.toList)).Pairwise (· ≤ ·) ∧
        ∀ item ∈ attributes, ∃ oid v, fields 0x30 item = .ok [oid, v] ∧
          (∃ o, Der.oid oid = .ok o) ∧ Der.validate v = .ok () := by
  unfold readName
  simp only [bind_ok_iff, forM_ok_iff, ensure_ok_iff, exists_const]
  refine exists_congr fun rdns => and_congr_right fun _ => forall₂_congr fun rdn _ => ?_
  simp only [fields, Der.children, bind_ok_iff, ensure_ok_iff, liftDerError_ok_iff, pure,
    Except.pure, Except.ok.injEq, exists_const]
  constructor
  · rintro ⟨tag, found, hh, hne, hasc, hall⟩
    refine ⟨_, ⟨tag, found, hh, rfl⟩, by simpa using hne,
      (Proofs.Der.isChain_encodingLe_iff_pairwise hh).mp hasc, ?_⟩
    rw [List.forall_mem_map]
    intro header hm
    obtain ⟨children, hc, h⟩ := hall header hm
    rcases children with _ | ⟨oid, _ | ⟨v, _ | ⟨other, rest⟩⟩⟩
    · simp [throw, throwThe, MonadExceptOf.throw] at h
    · simp [throw, throwThe, MonadExceptOf.throw] at h
    · simp only [bind_ok_iff, liftDerError_ok_iff] at h
      obtain ⟨o, ho, w, hw, -⟩ := h
      exact ⟨oid, v, hc, ⟨o, ho⟩, hw⟩
    · simp [throw, throwThe, MonadExceptOf.throw] at h
  · rintro ⟨_, ⟨tag, found, hh, rfl⟩, hne, hpw, hall⟩
    refine ⟨tag, found, hh, by simpa using hne,
      (Proofs.Der.isChain_encodingLe_iff_pairwise hh).mpr hpw, ?_⟩
    rw [List.forall_mem_map] at hall
    intro header hm
    obtain ⟨oid, v, hc, ⟨o, ho⟩, hw⟩ := hall header hm
    refine ⟨[oid, v], hc, ?_⟩
    simp [ho, hw, liftDerError, Except.mapError, bind, Except.bind]

/-- A certificate reads exactly when each of its fields reads, in their order in RFC 5280 §4.1. -/
theorem readCertificate_eq_ok_iff {input : ByteArray} {certificate : Certificate} :
    -- Reading the input returns `certificate`.
    readCertificate input = .ok certificate ↔
      -- Some DER values of the certificate and its version satisfy the facts below.
      ∃ outer tbs algorithm signature values version rest serial innerAlgorithm issuer validity
        subject spki tail keyAlgorithm key,
        -- The input is exactly one SEQUENCE `outer`, with no byte after it.
        Der.exact 0x30 input = .ok outer ∧
        -- That SEQUENCE holds the signed part, the signature algorithm and the signature.
        fields 0x30 outer = .ok [tbs, algorithm, signature] ∧
        -- The algorithm reads as the signature algorithm and parameters of `certificate`.
        readAlgorithm algorithm =
          .ok (certificate.signatureAlgorithm, certificate.signatureParameters) ∧
        -- The signature is a BIT STRING that holds the signature of `certificate`.
        Der.bitString signature = .ok certificate.signature ∧
        -- The signed part is a SEQUENCE of the values `values`.
        fields 0x30 tbs = .ok values ∧
        -- The values have a first value.
        (∃ first others, values = first :: others ∧
          -- The first value has the explicit tag 0 of the version.
          (first.tag = 0xa0 ∧
          -- It holds exactly one INTEGER, which reads as the natural number `version`.
          (∃ integer, Der.exact 2 first.content = .ok integer ∧
            Der.natural integer = .ok version) ∧
          -- The version is v2 or v3, since DER omits a value equal to its default v1.
          (version = 1 ∨ version = 2) ∧
          -- The fields after the version are the other values.
          rest = others ∨
          -- Or the first value has another tag.
          first.tag ≠ 0xa0 ∧
          -- Then the version is v1, whose value is 0.
          version = 0 ∧
          -- And the fields after the version are all the values.
          rest = values)) ∧
        -- The fields after the version are the six fixed fields, then a tail.
        rest = serial :: innerAlgorithm :: issuer :: validity :: subject :: spki :: tail ∧
        -- The serial number is an INTEGER.
        (∃ n, Der.integer serial = .ok n) ∧
        -- The inner algorithm reads as an algorithm identifier.
        (∃ a, readAlgorithm innerAlgorithm = .ok a) ∧
        -- The algorithm in the signed part has the encoding of the algorithm outside it.
        innerAlgorithm.encoded = algorithm.encoded ∧
        -- The issuer reads as a Name.
        readName issuer = .ok () ∧
        -- The subject reads as a Name.
        readName subject = .ok () ∧
        -- The validity reads as the two endpoints of the validity period of `certificate`.
        readValidity validity = .ok (certificate.notBefore, certificate.notAfter) ∧
        -- The public key info is a SEQUENCE of a key algorithm and a key.
        fields 0x30 spki = .ok [keyAlgorithm, key] ∧
        -- The key algorithm reads as an algorithm identifier.
        (∃ a, readAlgorithm keyAlgorithm = .ok a) ∧
        -- The key is a BIT STRING.
        (∃ bits, Der.bitString key = .ok bits) ∧
        -- The tail reads as the unique identifier flags and the extensions of `certificate`.
        readTail version tail =
          .ok (certificate.issuerUniqueId, certificate.subjectUniqueId, certificate.extensions) ∧
        -- The result keeps the encoding of the signed part.
        certificate.tbs = tbs.encoded ∧
        -- The result keeps the encoding of the public key info.
        certificate.spki = spki.encoded ∧
        -- The result keeps the encoding of the issuer.
        certificate.issuer = issuer.encoded ∧
        -- The result keeps the encoding of the subject.
        certificate.subject = subject.encoded := by
  constructor
  · intro parsed
    unfold readCertificate at parsed
    simp only [bind_ok_iff, liftDerError_ok_iff] at parsed
    obtain ⟨outer, hOuter, children, hChildren, h⟩ := parsed
    rcases children with _ | ⟨tbs, _ | ⟨algorithm, _ | ⟨signature, _ | ⟨x, more⟩⟩⟩⟩ <;>
      simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at h
    simp only [bind_ok_iff, liftDerError_ok_iff] at h
    obtain ⟨⟨oid, params⟩, hAlg, sig, hSig, values, hValues, h⟩ := h
    rcases values with _ | ⟨first, others⟩
    · simp [bind, Except.bind] at h
    -- Both version branches end in the same match on the fields after the version.
    by_cases hv : first.tag = 0xa0
    · simp only [hv, ite_true, bind_ok_iff, liftDerError_ok_iff, ensure_ok_iff, pure, Except.pure,
        Except.ok.injEq, exists_eq_left'] at h
      obtain ⟨integer, hInt, version, hNat, -, hRange, h⟩ := h
      split at h
      · simp only [bind_ok_iff, liftDerError_ok_iff, ensure_ok_iff] at h
        obtain ⟨n, hn, a, ha, -, henc, ⟨⟩, hIss, ⟨⟩, hSub, times, hTimes, kf, hkf, h⟩ := h
        split at h
        · simp only [bind_ok_iff, liftDerError_ok_iff, Except.ok.injEq] at h
          obtain ⟨b, hb, bits, hbits, read, hRead, rfl⟩ := h
          exact ⟨outer, tbs, algorithm, signature, _, _, _, _, _, _, _, _, _, _, _, _, hOuter,
            hChildren, hAlg, hSig, hValues, ⟨first, _, rfl, .inl ⟨hv, ⟨integer, hInt, hNat⟩, hRange,
            rfl⟩⟩, rfl, ⟨n, hn⟩, ⟨a, ha⟩, henc, hIss, hSub, hTimes, hkf, ⟨b, hb⟩, ⟨bits, hbits⟩,
            hRead, rfl, rfl, rfl, rfl⟩
        · simp [bind, Except.bind] at h
      · simp at h
    · simp only [hv, ite_false, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
        exists_eq_left'] at h
      split at h
      · simp only [bind_ok_iff, liftDerError_ok_iff, ensure_ok_iff] at h
        obtain ⟨n, hn, a, ha, -, henc, ⟨⟩, hIss, ⟨⟩, hSub, times, hTimes, kf, hkf, h⟩ := h
        split at h
        · simp only [bind_ok_iff, liftDerError_ok_iff, Except.ok.injEq] at h
          obtain ⟨b, hb, bits, hbits, read, hRead, rfl⟩ := h
          exact ⟨outer, tbs, algorithm, signature, _, _, _, _, _, _, _, _, _, _, _, _, hOuter,
            hChildren, hAlg, hSig, hValues, ⟨first, _, rfl, .inr ⟨hv, rfl, rfl⟩⟩, ‹_›, ⟨n, hn⟩,
            ⟨a, ha⟩, henc, hIss, hSub, hTimes, hkf, ⟨b, hb⟩, ⟨bits, hbits⟩, hRead, rfl, rfl, rfl,
            rfl⟩
        · simp [bind, Except.bind] at h
      · simp at h
  · rintro ⟨outer, tbs, algorithm, signature, values, version, rest, serial, innerAlgorithm, issuer,
      validity, subject, spki, tail, keyAlgorithm, key, hOuter, hChildren, hAlg, hSig, hValues,
      ⟨first, others, rfl, hVersion⟩, rfl, ⟨n, hn⟩, ⟨a, ha⟩, henc, hIss, hSub, hTimes, hkf, ⟨b, hb⟩,
      ⟨bits, hbits⟩, hRead, htbs, hspki, hissuer, hsubject⟩
    cases certificate
    simp only at htbs hspki hissuer hsubject hAlg hSig hTimes hRead
    subst htbs hspki hissuer hsubject
    rcases hVersion with ⟨hv, ⟨integer, hInt, hNat⟩, hRange, rfl⟩ | ⟨hv, rfl, hrest⟩
    · simp [readCertificate, hOuter, hChildren, hAlg, hSig, hValues, hv, hInt, hNat, hRange, hn,
        ha, henc, hIss, hSub, hTimes, hkf, hb, hbits, hRead, liftDerError, Except.mapError, ensure,
        bind, Except.bind, pure, Except.pure]
    · obtain ⟨rfl, rfl⟩ := List.cons.inj hrest
      simp [readCertificate, hOuter, hChildren, hAlg, hSig, hValues, hv, hn,
        ha, henc, hIss, hSub, hTimes, hkf, hb, hbits, hRead, liftDerError, Except.mapError, ensure,
        bind, Except.bind, pure, Except.pure]

/-- The validity endpoints of a parsed certificate are what its own validity field reads as.

The signed part is the first field of the certificate that the input bytes encode.

The validity is the fourth field of the signed part, after the version when there is one. -/
theorem readCertificate_validity {bytes : ByteArray} {certificate : Certificate}
    (parsed : readCertificate bytes = .ok certificate) :
    ∃ outer tbs rest values validity, liftDerError (Der.exact 0x30 bytes) = .ok outer ∧
      fields 0x30 outer = .ok (tbs :: rest) ∧ tbs.encoded = certificate.tbs ∧
      fields 0x30 tbs = .ok values ∧
      values[if values.head?.map (·.tag) = some 0xa0 then 4 else 3]? = some validity ∧
      readValidity validity = .ok (certificate.notBefore, certificate.notAfter) := by
  obtain ⟨outer, tbs, algorithm, signature, values, _, rest, _, _, _, validity, _, _, _, _, _,
    hOuter, hChildren, -, -, hValues, ⟨first, others, rfl, hVersion⟩,
    hRest, -, -, -, -, -, hTimes, -, -, -, -, htbs, -, -, -⟩ := readCertificate_eq_ok_iff.mp parsed
  refine ⟨outer, tbs, [algorithm, signature], first :: others, validity,
    liftDerError_ok_iff.mpr hOuter,
    hChildren, htbs.symm, hValues, ?_, hTimes⟩
  rcases hVersion with ⟨hv, -, -, rfl⟩ | ⟨hv, -, rfl⟩
  · simp [hv, hRest]
  · cases hRest
    simp [hv]

/-- Bytes read as a SignedKey exactly when they are the DER of a SEQUENCE of two OCTET STRINGs.

The key is the content of the first string, and the signature the content of the second. -/
theorem readSignedKey_eq_ok_iff {bytes key signature : ByteArray} :
    readSignedKey bytes = .ok (key, signature) ↔ ∃ sequence first last,
      liftDerError (Der.exact 0x30 bytes) = .ok sequence ∧
        fields 0x30 sequence = .ok [first, last] ∧
        first.tag = 4 ∧ last.tag = 4 ∧ first.content = key ∧ last.content = signature := by
  unfold readSignedKey
  rw [bind_ok_iff]
  constructor
  · rintro ⟨sequence, hs, h⟩
    obtain ⟨children, hc, h⟩ := bind_ok_iff.mp h
    rcases children with _ | ⟨first, _ | ⟨last, _ | ⟨other, rest⟩⟩⟩
    · simp [throw, throwThe, MonadExceptOf.throw] at h
    · simp [throw, throwThe, MonadExceptOf.throw] at h
    · simp only [bind_ok_iff, ensure_ok_iff, pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at h
      obtain ⟨_, ⟨h1, h2⟩, rfl, rfl⟩ := h
      exact ⟨sequence, first, last, hs, hc, h1, h2, rfl, rfl⟩
    · simp [throw, throwThe, MonadExceptOf.throw] at h
  · rintro ⟨sequence, first, last, hs, hc, h1, h2, rfl, rfl⟩
    refine ⟨sequence, hs, bind_ok_iff.mpr ⟨[first, last], hc, ?_⟩⟩
    simp [h1, h2, ensure, bind, Except.bind, pure, Except.pure]

/-! ## The values of the extension errors -/

/-- A list with a repeated value names one that occurs at least twice. -/
theorem firstRepeated_some (l : List (List UInt8)) (h : ¬ l.Nodup) :
    ∃ x, firstRepeated l = some x ∧ 2 ≤ l.count x := by
  -- The list has a repeated value, so the search finds one, which occurs at least twice.
  cases found : firstRepeated l with
  | none => exact absurd ((firstRepeated_eq_none_iff l).mp found) h
  | some x => exact ⟨x, rfl, two_le_count_of_firstRepeated found⟩

/-- OIDs repeat exactly when their bytes repeat, so the reader may search the bytes. -/
theorem nodup_iff_nodup_bytes (l : List ByteArray) :
    l.Nodup ↔ (l.map (·.data.toList)).Nodup := by
  -- Two OIDs with the same bytes are the same OID.
  refine (List.nodup_map_iff ?_).symm
  intro a b h
  cases a; cases b; simp_all

/-- Extensions have no repeated OID bytes exactly when their OIDs never repeat. -/
private theorem firstRepeated_oids_eq_none_iff {extensions : List Extension} :
    firstRepeated (extensions.map fun x => x.oid.data.toList) = none ↔
      (extensions.map (·.oid)).Nodup := by
  rw [firstRepeated_eq_none_iff, nodup_iff_nodup_bytes, List.map_map]
  rfl

/-- A step of unit type succeeds with some value exactly when it succeeds with the unit. -/
private theorem exists_eq_ok_unit {ε : Type} {x : Except ε Unit} :
    (∃ u, x = .ok u) ↔ x = .ok () :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨(), h⟩⟩

/-- The fields after the public key read exactly when in order and under their version rules. -/
theorem readTail_eq_ok_iff
    -- `tail` holds the fields after the public key, `version` is a version, and the flags are any.
    {version : Nat} {tail : List Der.Value} {issuer subject : Bool}
    -- `extensions` is any list of extensions.
    {extensions : List Extension} :
    -- Reading the tail under `version` returns the two flags and the extensions.
    readTail version tail = .ok (issuer, subject, extensions) ↔
      -- The tail is a part for each unique identifier, then a part for the extensions.
      ∃ first second last, tail = first ++ second ++ last ∧
        -- The issuer identifier is absent and its flag is clear.
        (first = [] ∧ issuer = false ∨
          -- Or it is one value and its flag is set.
          ∃ id, first = [id] ∧ issuer = true ∧
          -- That value has the tag 0x81.
          id.tag = 0x81 ∧
          -- The version is v2 or later.
          1 ≤ version ∧
          -- Its content is a valid BIT STRING content.
          Der.validBits id.content = .ok ()) ∧
        -- The subject identifier is absent and its flag is clear.
        (second = [] ∧ subject = false ∨
          -- Or it is one value and its flag is set.
          ∃ id, second = [id] ∧ subject = true ∧
          -- That value has the tag 0x82.
          id.tag = 0x82 ∧
          -- The version is v2 or later.
          1 ≤ version ∧
          -- Its content is a valid BIT STRING content.
          Der.validBits id.content = .ok ()) ∧
        -- The extensions are absent and the list is empty.
        (last = [] ∧ extensions = [] ∨
          -- Or they are one wrapper value, with a SEQUENCE and its values.
          ∃ wrapper sequence values, last = [wrapper] ∧
          -- The version is v3, whose value is 2.
          version = 2 ∧
          -- The wrapper has the explicit tag 3.
          wrapper.tag = 0xa3 ∧
          -- Its content is exactly one SEQUENCE.
          Der.exact 0x30 wrapper.content = .ok sequence ∧
          -- That SEQUENCE holds the values.
          fields 0x30 sequence = .ok values ∧
          -- There is at least one value.
          values ≠ [] ∧
          -- The values read in order as the extensions.
          values.mapM readExtension = .ok extensions ∧
          -- No two extensions have the same OID.
          (extensions.map (·.oid)).Nodup) := by
  constructor
  · intro h
    -- At most three fields follow the key, so the shorter tails are the cases to read.
    rcases tail with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
    · simp [readTail, bind, Except.bind, pure, Except.pure] at h
      exact ⟨[], [], [], rfl, by simp_all⟩
    · by_cases ha : a.tag = 0x81
      · exact ⟨[a], [], [], rfl, by
          simp_all [readTail, bind_ok_iff, ensure_ok_iff, liftDerError_ok_iff, pure, Except.pure,
            exists_eq_ok_unit]⟩
      by_cases hb : a.tag = 0x82
      · exact ⟨[], [a], [], rfl, by
          simp_all [readTail, bind_ok_iff, ensure_ok_iff, liftDerError_ok_iff, pure, Except.pure,
            exists_eq_ok_unit]⟩
      simp [readTail, ha, hb, ok_bind, bind_ok_iff, ensure_ok_iff, liftDerError_ok_iff, pure,
        Except.pure] at h
      obtain ⟨⟨hv, hw⟩, sq, hsq, vs, hvs, hne, exts, hm, hfin⟩ := h
      -- The check of repeated OIDs passes, or the read fails.
      split at hfin
      · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hfin
      rename_i hr
      simp only [Except.ok.injEq, Prod.mk.injEq] at hfin
      obtain ⟨rfl, rfl, rfl⟩ := hfin
      refine ⟨[], [], [a], rfl, .inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩,
        .inr ⟨_, sq, vs, rfl, hv, hw, hsq, hvs, hne, hm, firstRepeated_oids_eq_none_iff.mp hr⟩⟩
    · by_cases ha : a.tag = 0x81
      · by_cases hb : b.tag = 0x82
        · exact ⟨[a], [b], [], rfl, by
            simp_all [readTail, bind_ok_iff, ensure_ok_iff, liftDerError_ok_iff, pure, Except.pure,
              exists_eq_ok_unit]⟩
        simp [readTail, ha, hb, ok_bind, bind_ok_iff, ensure_ok_iff, liftDerError_ok_iff, pure,
          Except.pure, exists_eq_ok_unit] at h
        obtain ⟨hva, ba, ⟨hv, hw⟩, sq, hsq, vs, hvs, hne, exts, hm, hfin⟩ := h
        -- The check of repeated OIDs passes, or the read fails.
        split at hfin
        · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hfin
        rename_i hr
        simp only [Except.ok.injEq, Prod.mk.injEq] at hfin
        obtain ⟨rfl, rfl, rfl⟩ := hfin
        refine ⟨[a], [], [b], rfl, .inr ⟨a, rfl, rfl, ha, hva, ba⟩, .inl ⟨rfl, rfl⟩,
          .inr ⟨_, sq, vs, rfl, hv, hw, hsq, hvs, hne, hm, firstRepeated_oids_eq_none_iff.mp hr⟩⟩
      by_cases hb : a.tag = 0x82
      · simp [readTail, hb, ok_bind, bind_ok_iff, ensure_ok_iff, liftDerError_ok_iff, pure,
          Except.pure, exists_eq_ok_unit] at h
        obtain ⟨hva, ba, ⟨hv, hw⟩, sq, hsq, vs, hvs, hne, exts, hm, hfin⟩ := h
        -- The check of repeated OIDs passes, or the read fails.
        split at hfin
        · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hfin
        rename_i hr
        simp only [Except.ok.injEq, Prod.mk.injEq] at hfin
        obtain ⟨rfl, rfl, rfl⟩ := hfin
        refine ⟨[], [a], [b], rfl, .inl ⟨rfl, rfl⟩, .inr ⟨a, rfl, rfl, hb, hva, ba⟩,
          .inr ⟨_, sq, vs, rfl, hv, hw, hsq, hvs, hne, hm, firstRepeated_oids_eq_none_iff.mp hr⟩⟩
      · simp_all [readTail, bind_ok_iff, pure, Except.pure]
    · by_cases ha : a.tag = 0x81
      · by_cases hb : b.tag = 0x82
        · simp [readTail, ha, hb, ok_bind, bind_ok_iff, ensure_ok_iff, liftDerError_ok_iff, pure,
            Except.pure, exists_eq_ok_unit] at h
          obtain ⟨hva, ba, hvb, bb, ⟨hv, hw⟩, sq, hsq, vs, hvs, hne, exts, hm, hfin⟩ := h
          -- The check of repeated OIDs passes, or the read fails.
          split at hfin
          · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hfin
          rename_i hr
          simp only [Except.ok.injEq, Prod.mk.injEq] at hfin
          obtain ⟨rfl, rfl, rfl⟩ := hfin
          refine ⟨[a], [b], [c], rfl, .inr ⟨a, rfl, rfl, ha, hva, ba⟩,
            .inr ⟨b, rfl, rfl, hb, hvb, bb⟩,
            .inr ⟨_, sq, vs, rfl, hv, hw, hsq, hvs, hne, hm, firstRepeated_oids_eq_none_iff.mp hr⟩⟩
        · simp_all [readTail, bind_ok_iff, pure, Except.pure]
      by_cases hb : a.tag = 0x82 <;> simp_all [readTail, bind_ok_iff, pure, Except.pure]
    · by_cases ha : a.tag = 0x81
      · by_cases hb : b.tag = 0x82 <;> simp_all [readTail, bind_ok_iff, pure, Except.pure]
      by_cases hb : a.tag = 0x82 <;> simp_all [readTail, bind_ok_iff, pure, Except.pure]
  · rintro ⟨first, second, last, rfl, hf, hs, hl⟩
    rcases hf with ⟨rfl, rfl⟩ | ⟨i, rfl, rfl, hi, hvi, bi⟩ <;>
    rcases hs with ⟨rfl, rfl⟩ | ⟨j, rfl, rfl, hj, hvj, bj⟩ <;>
    rcases hl with ⟨rfl, rfl⟩ | ⟨w, sq, vs, rfl, hv, hw, hsq, hvs, hne, hm, hnd⟩
    all_goals try have hr := firstRepeated_oids_eq_none_iff.mpr hnd
    all_goals simp_all [readTail, bind, Except.bind, pure, Except.pure, ensure, liftDerError,
      Except.mapError]

/-- When a critical extension other than the libp2p one is present, the error names its OID. -/
theorem criticalOid_spec (es : List Extension)
    (h : es.all (fun ext => !ext.critical || ext.oid == libp2pOid) = false) :
    ∃ e ∈ es, e.critical = true ∧ (e.oid == libp2pOid) = false ∧
      criticalOid es = e.oid.data.toList := by
  have : ∃ e ∈ es, (e.critical && !(e.oid == libp2pOid)) = true := by
    simpa [List.all_eq_false] using h
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr this)
  have mem := List.mem_of_find?_eq_some he
  have q := List.find?_some he
  simp at q
  exact ⟨e, mem, q.1, by simpa using q.2, by simp [criticalOid, he]⟩

/-! ## The P-256 key of a certificate -/

open Proofs.Der (data_toList_eq_of_read_ok read_eq_ok_of_length_lt
  exists_read_of_children_eq_ok_pair children_eq_ok_cons_of_read children_empty)

/-- The fields of a value are its children, after a check of its tag. -/
theorem fields_ok_iff {tag : UInt8} {value : Der.Value} {values : List Der.Value} :
    fields tag value = .ok values ↔ value.tag = tag ∧ Der.children value.content = .ok values := by
  unfold fields
  by_cases ht : value.tag = tag
  · cases Der.children value.content <;>
      simp [ensure, ht, liftDerError, Except.mapError, bind, Except.bind]
  · simp only [ensure, ht, ite_false, bind, Except.bind, reduceCtorEq, false_and]

/-- An AlgorithmIdentifier reads exactly when it is a SEQUENCE of an OID and at most one value.

It reads as the OID content and the encoding of the value, which is valid DER.

Without a value, the parameters read as no octets. -/
theorem readAlgorithm_eq_ok_iff {value : Der.Value} {oid : Oid} {parameters : ByteArray} :
    readAlgorithm value = .ok (oid, parameters) ↔ ∃ algorithm, Der.oid algorithm = .ok oid ∧
      ((fields 0x30 value = .ok [algorithm] ∧ parameters = .empty) ∨
        ∃ parameter, fields 0x30 value = .ok [algorithm, parameter] ∧
          Der.validate parameter = .ok () ∧ parameters = parameter.encoded) := by
  unfold readAlgorithm
  rw [bind_ok_iff]
  constructor
  · rintro ⟨children, hc, h⟩
    rcases children with _ | ⟨a, _ | ⟨p, _ | ⟨_, _⟩⟩⟩
    · simp [throw, throwThe, MonadExceptOf.throw] at h
    · obtain ⟨o, ho, h⟩ := bind_ok_iff.mp h
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨a, liftDerError_ok_iff.mp ho, .inl ⟨hc, rfl⟩⟩
    · obtain ⟨u, hv, h⟩ := bind_ok_iff.mp h
      obtain ⟨o, ho, h⟩ := bind_ok_iff.mp h
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨a, liftDerError_ok_iff.mp ho, .inr ⟨p, hc, liftDerError_ok_iff.mp hv, rfl⟩⟩
    · simp [throw, throwThe, MonadExceptOf.throw] at h
  · rintro ⟨a, ho, (⟨hc, rfl⟩ | ⟨p, hc, hv, rfl⟩)⟩
    · exact ⟨[a], hc, bind_ok_iff.mpr ⟨_, liftDerError_ok_iff.mpr ho, rfl⟩⟩
    · refine ⟨[a, p], hc, bind_ok_iff.mpr ⟨(), liftDerError_ok_iff.mpr hv, ?_⟩⟩
      exact bind_ok_iff.mpr ⟨_, liftDerError_ok_iff.mpr ho, rfl⟩

/-- Read parameters are empty exactly when the AlgorithmIdentifier omits them.

So the empty parameters that authentication requires of the signature algorithm are absent ones. -/
theorem readAlgorithm_isEmpty_iff {value : Der.Value} {oid : Oid} {parameters : ByteArray}
    (h : readAlgorithm value = .ok (oid, parameters)) :
    parameters.isEmpty = true ↔ ∃ algorithm, fields 0x30 value = .ok [algorithm] := by
  obtain ⟨a, -, (⟨hc, rfl⟩ | ⟨p, hc, -, rfl⟩)⟩ := readAlgorithm_eq_ok_iff.mp h
  · exact ⟨fun _ => ⟨a, hc⟩, fun _ => rfl⟩
  · -- A value read from the children has a header, so its encoding is never empty.
    have hp := (Proofs.Der.children_sizes (fields_ok_iff.mp hc).2 p (by simp)).1
    constructor
    · intro he
      have h0 : p.encoded.size = 0 := by simpa [ByteArray.isEmpty] using he
      omega
    · rintro ⟨b, hb⟩
      rw [hc] at hb
      simp at hb

/-- An input that the uncompressed decoder accepts is 65 octets. -/
private theorem length_of_decodeUncompressed {key : ByteArray}
    {point : Cryptography.Secp256r1.Point}
    (h : Cryptography.Secp256r1.Point.decodeUncompressed key = some point) :
    key.data.toList.length = 65 := by
  unfold Cryptography.Secp256r1.Point.decodeUncompressed at h
  split at h
  · rw [Array.length_toList]
    exact ‹key.size = 65›
  · cases h

/-- The content octets of the algorithm id-ecPublicKey with the curve secp256r1. -/
private abbrev p256Algorithm : List UInt8 :=
  [0x06, 0x07, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01,
    0x06, 0x08, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x03, 0x01, 0x07]

/-- A P-256 key reads from an SPKI exactly when the SPKI is 26 fixed octets, then its encoding. -/
theorem readP256_eq_ok_iff {spki : ByteArray} {point : Cryptography.Secp256r1.Point} :
    -- Reading the public key info returns `point`.
    readP256 spki = .ok point ↔
      -- Some bytes are the uncompressed encoding of `point` (RFC 5480 §2.2).
      ∃ key, Cryptography.Secp256r1.Point.decodeUncompressed key = some point ∧
      -- The info is these 26 octets, then those bytes, so every other form is rejected.
      spki.data.toList = [
        -- Two SEQUENCE headers come first, of 89 octets and of the 19-octet algorithm.
        0x30, 0x59, 0x30, 0x13,
        -- Then comes the key type OID `1.2.840.10045.2.1`, id-ecPublicKey of RFC 5480 §2.1.1.
        0x06, 0x07, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01,
        -- Then comes the curve OID `1.2.840.10045.3.1.7`, secp256r1 of RFC 5480 §2.1.1.1.
        0x06, 0x08, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x03, 0x01, 0x07,
        -- A BIT STRING header of 66 octets with no unused bits comes last.
        0x03, 0x42, 0x00] ++
          key.data.toList := by
  constructor
  · intro h
    unfold readP256 at h
    obtain ⟨sequence, hseq, h1⟩ := bind_ok_iff.mp h
    obtain ⟨values, hvalues, h2⟩ := bind_ok_iff.mp h1
    rcases values with _ | ⟨algorithm, _ | ⟨key, _ | ⟨_, _⟩⟩⟩
    · simp [throw, throwThe, MonadExceptOf.throw] at h2
    · simp [throw, throwThe, MonadExceptOf.throw] at h2
    rotate_left
    · simp [throw, throwThe, MonadExceptOf.throw] at h2
    obtain ⟨⟨oid, parameter⟩, halg, h3⟩ := bind_ok_iff.mp h2
    obtain ⟨curve, hcurve, h4⟩ := bind_ok_iff.mp h3
    obtain ⟨curveOid, hcurveOid, h5⟩ := bind_ok_iff.mp h4
    obtain ⟨hensure, h6⟩ := bind_unit_ok_iff.mp h5
    obtain ⟨bytes, hbytes, h7⟩ := bind_ok_iff.mp h6
    clear h h1 h2 h3 h4 h5 h6
    obtain ⟨rfl, rfl⟩ := ensure_ok_iff.mp hensure
    cases hdec : Cryptography.Secp256r1.Point.decodeUncompressed bytes with
    | none => simp [hdec, throw, throwThe, MonadExceptOf.throw] at h7
    | some p =>
    simp only [hdec, pure, Except.pure, Except.ok.injEq] at h7
    subst h7
    refine ⟨bytes, hdec, ?_⟩
    have hk := length_of_decodeUncompressed hdec
    -- The algorithm holds the key type and one parameter, the curve.
    unfold readAlgorithm at halg
    obtain ⟨parts, hparts, halg⟩ := bind_ok_iff.mp halg
    obtain ⟨atag, achildren⟩ := fields_ok_iff.mp hparts
    rcases parts with _ | ⟨o, _ | ⟨q, _ | ⟨_, _⟩⟩⟩
    · simp [throw, throwThe, MonadExceptOf.throw] at halg
    · obtain ⟨b, -, halg⟩ := bind_ok_iff.mp halg
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at halg
      obtain ⟨-, rfl⟩ := halg
      have empty : Der.exact 6 ByteArray.empty = .error (.truncated 2 0) := rfl
      rw [liftDerError_ok_iff, empty] at hcurve
      cases hcurve
    rotate_left
    · simp [throw, throwThe, MonadExceptOf.throw] at halg
    obtain ⟨-, -, halg⟩ := bind_ok_iff.mp halg
    obtain ⟨b, hb, halg⟩ := bind_ok_iff.mp halg
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at halg
    obtain ⟨rfl, rfl⟩ := halg
    -- Each value is short, so its octets are its tag, its length and its content.
    obtain ⟨otag, ocontent, -⟩ := Proofs.Der.oid_ok_iff.mp (liftDerError_ok_iff.mp hb)
    obtain ⟨ctag, ccontent, -⟩ := Proofs.Der.oid_ok_iff.mp (liftDerError_ok_iff.mp hcurveOid)
    obtain ⟨crest, hcread, cempty⟩ := Proofs.Der.exact_ok_iff.mp (liftDerError_ok_iff.mp hcurve)
    obtain ⟨hcread, -⟩ := Proofs.Der.readTag_ok_iff.mp hcread
    obtain ⟨ktag, kcontent⟩ := Proofs.Der.bitString_ok_iff.mp (liftDerError_ok_iff.mp hbytes)
    obtain ⟨s1, s2, hoRead, hqRead, s2empty⟩ := exists_read_of_children_eq_ok_pair achildren
    obtain ⟨r1, r2, haRead, hkRead, r2empty⟩ :=
      exists_read_of_children_eq_ok_pair (fields_ok_iff.mp hvalues).2
    obtain ⟨srest, hsread, sempty⟩ := Proofs.Der.exact_ok_iff.mp (liftDerError_ok_iff.mp hseq)
    obtain ⟨hsread, stag⟩ := Proofs.Der.readTag_ok_iff.mp hsread
    have hq : q.encoded.data.toList =
        [0x06, 0x08, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x03, 0x01, 0x07] := by
      rw [data_toList_eq_of_read_ok hcread
        (content := [0x2a, 0x86, 0x48, 0xce, 0x3d, 0x03, 0x01, 0x07])
        (by rw [← ccontent]; rfl) (by decide), ctag, data_toList_eq_nil_of_isEmpty cempty]
      rfl
    have hs1 : s1.data.toList = q.encoded.data.toList := by
      obtain ⟨-, -, hin, -⟩ := Proofs.Der.read_ok_iff.mp hqRead
      rw [hin, data_toList_eq_nil_of_isEmpty s2empty, List.append_nil]
    have hacontent : algorithm.content.data.toList = p256Algorithm := by
      rw [data_toList_eq_of_read_ok hoRead (content := [0x2a, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01])
        (by rw [← ocontent]; rfl) (by decide), otag, hs1, hq]
      rfl
    have hr1 : r1.data.toList = [0x03, 0x42, 0x00] ++ bytes.data.toList := by
      rw [data_toList_eq_of_read_ok hkRead kcontent (by simp [hk]), ktag,
        data_toList_eq_nil_of_isEmpty r2empty]
      simp [hk]
    have hscontent : sequence.content.data.toList =
        [0x30, 0x13] ++ p256Algorithm ++ [0x03, 0x42, 0x00] ++ bytes.data.toList := by
      rw [data_toList_eq_of_read_ok haRead hacontent (by decide), atag, hr1]
      rfl
    rw [data_toList_eq_of_read_ok hsread hscontent (by simp [hk]), stag,
      data_toList_eq_nil_of_isEmpty sempty]
    simp [hk]
  · rintro ⟨⟨⟨key⟩⟩, hdec, hspki⟩
    have hk := length_of_decodeUncompressed hdec
    simp only at hk hspki
    obtain ⟨data⟩ := spki
    have hdata : data = (0x30 :: UInt8.ofNat (0x30 :: UInt8.ofNat p256Algorithm.length ::
        (p256Algorithm ++ (3 :: UInt8.ofNat (0 :: key).length :: ((0 :: key) ++ [])))).length ::
        ((0x30 :: UInt8.ofNat p256Algorithm.length ::
        (p256Algorithm ++ (3 :: UInt8.ofNat (0 :: key).length :: ((0 :: key) ++ [])))) ++
          [])).toArray := by
      apply Array.toList_inj.mp
      rw [show data.toList = _ from hspki]
      simp [hk]
    subst hdata
    have hkey := read_eq_ok_of_length_lt (tag := 3) (content := 0 :: key) (rest := [])
      (by decide) (by decide)
      (by simp [hk])
    have halgorithm := read_eq_ok_of_length_lt (tag := 0x30) (content := p256Algorithm)
      (rest := 3 :: UInt8.ofNat (0 :: key).length :: ((0 :: key) ++ [])) (by decide) (by decide)
      (by decide)
    have hsequence := read_eq_ok_of_length_lt (tag := 0x30) (rest := []) (by decide) (by decide)
      (content := 0x30 :: UInt8.ofNat p256Algorithm.length ::
        (p256Algorithm ++ (3 :: UInt8.ofNat (0 :: key).length :: ((0 :: key) ++ []))))
      (by simp [hk])
    have hexact := Proofs.Der.exact_ok_iff.mpr
      ⟨_, Proofs.Der.readTag_ok_iff.mpr ⟨hsequence, rfl⟩, rfl⟩
    have hchildren := children_eq_ok_cons_of_read halgorithm
      (children_eq_ok_cons_of_read hkey children_empty)
    have hcurve : Der.exact 6 ⟨#[0x06, 0x08, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x03, 0x01, 0x07]⟩ =
        .ok ⟨6, ⟨#[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x03, 0x01, 0x07]⟩,
          ⟨#[0x06, 0x08, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x03, 0x01, 0x07]⟩⟩ := by
      rfl
    have hparameters : readAlgorithm ⟨0x30, ⟨p256Algorithm.toArray⟩,
        ⟨(0x30 :: UInt8.ofNat p256Algorithm.length :: p256Algorithm).toArray⟩⟩ =
        .ok (ecPublicKeyOid, ⟨#[0x06, 0x08, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x03, 0x01, 0x07]⟩) := by
      rfl
    have hbits : Der.bitString ⟨3, ⟨(0 :: key).toArray⟩,
        ⟨(3 :: UInt8.ofNat (0 :: key).length :: (0 :: key)).toArray⟩⟩ = .ok ⟨key.toArray⟩ :=
      Proofs.Der.bitString_ok_iff.mpr ⟨rfl, by simp⟩
    have hoid : Der.oid ⟨6, ⟨#[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x03, 0x01, 0x07]⟩,
        ⟨#[0x06, 0x08, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x03, 0x01, 0x07]⟩⟩ = .ok p256Oid := by
      rfl
    unfold readP256
    refine bind_ok_iff.mpr ⟨_, liftDerError_ok_iff.mpr hexact, ?_⟩
    refine bind_ok_iff.mpr
      ⟨_, fields_ok_iff.mpr ⟨rfl, hchildren⟩, ?_⟩
    dsimp only
    refine bind_ok_iff.mpr ⟨_, hparameters, ?_⟩
    refine bind_ok_iff.mpr ⟨_, liftDerError_ok_iff.mpr hcurve, ?_⟩
    refine bind_ok_iff.mpr ⟨_, liftDerError_ok_iff.mpr hoid, ?_⟩
    refine bind_unit_ok_iff.mpr ⟨ensure_ok_iff.mpr ⟨rfl, rfl⟩, ?_⟩
    refine bind_ok_iff.mpr ⟨_, liftDerError_ok_iff.mpr hbits, ?_⟩
    simp [hdec, pure, Except.pure]

/-- An SPKI that a P-256 key reads from is 91 octets.

That is the length that the host key check of authentication requires of an ECDSA key. -/
theorem size_of_readP256_eq_ok {spki : ByteArray} {point : Cryptography.Secp256r1.Point}
    (h : readP256 spki = .ok point) : spki.size = 91 := by
  obtain ⟨key, hdec, hspki⟩ := readP256_eq_ok_iff.mp h
  rw [size_eq_length, hspki, List.length_append, length_of_decodeUncompressed hdec]
  rfl

/-! ## Error codes -/

/-- Two errors with one code come from one constructor. -/
theorem _root_.EthLib.Networking.Libp2p.Tls.TlsCertError.code_injective (e₁ e₂ : TlsCertError)
    (h : e₁.code = e₂.code) : e₁.ctorIdx = e₂.ctorIdx := by
  code_injective TlsCertError.code

end EthLib.Networking.Proofs.Libp2p.Tls
