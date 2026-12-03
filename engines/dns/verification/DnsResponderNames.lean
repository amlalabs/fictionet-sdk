import FictionetEngineDns
import Dns.Facts.ProtoSpec
import DnsEngineNames

/-! # The responder's name tests and QTYPE selection against `rfc/dns`

* `strictly_below_rfc`: `responder::names::strictly_below` on two valid
  uncompressed names is `Name.AtOrBelow` without `Name.Equiv` (the test RFC
  6672 3.2 step 3c and `Zone.DnameMatch` make of a DNAME's owner).
* `selects_rfc`: `responder::resolve::selects` is `QuestionSelectsType`
  (RFC 1035 3.2.3), for every QTYPE and TYPE. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResponderNames

theorem equiv_length {n1 n2 : Dns.Name} (h : Dns.Name.Equiv n1 n2) : n1.length = n2.length := by
  have := congrArg List.length h
  simpa [Dns.Name.canon] using this

theorem atOrBelow_length {n1 n2 : Dns.Name} (h : Dns.Name.AtOrBelow n1 n2) :
    n2.length ≤ n1.length := by
  have := h.length_le
  simpa [Dns.Name.canon] using this

theorem atOrBelow_equiv_of_length {n1 n2 : Dns.Name} (h : Dns.Name.AtOrBelow n1 n2)
    (hl : n1.length = n2.length) : Dns.Name.Equiv n1 n2 := by
  unfold Dns.Name.Equiv
  exact (h.eq_of_length (by simp [Dns.Name.canon, hl])).symm

/-- `strictly_below` reads two valid names in place: the first is at or below
the second and not the same name. -/
theorem strictly_below_rfc (x y : Slice Std.U8) (a b : Std.Usize)
    (n1 n2 : Dns.Name) (r1 r2 : Dns.Bytes)
    (hv1 : Dns.Name.Valid n1) (hv2 : Dns.Name.Valid n2)
    (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = Dns.Name.flat n1 ++ r1)
    (hy : (y.val.drop b.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = Dns.Name.flat n2 ++ r2) :
    ∃ res, responder.names.strictly_below x a y b = ok res ∧
      (res = true ↔ Dns.Name.AtOrBelow n1 n2 ∧ ¬ Dns.Name.Equiv n1 n2) := by
  obtain ⟨mine, hmine, hminev⟩ := DnsEngineNames.zones_labels_rfc x a n1 r1 hv1 hx
  obtain ⟨theirs, htheirs, htheirsv⟩ := DnsEngineNames.zones_labels_rfc y b n2 r2 hv2 hy
  by_cases hle : mine ≤ theirs
  · refine ⟨false, ?_, ?_⟩
    · simp only [responder.names.strictly_below, hmine, htheirs, bind_ok, hle, ↓reduceIte]
    · have hlev : n1.length ≤ n2.length := by scalar_tac
      constructor
      · intro hf; cases hf
      · rintro ⟨hab, hne⟩
        exact (hne (atOrBelow_equiv_of_length hab (by have := atOrBelow_length hab; omega))).elim
  · have hlt : n2.length < n1.length := by scalar_tac
    obtain ⟨res, hres, hiff⟩ := DnsEngineNames.zones_below_rfc x y a b n1 n2 r1 r2 hv1 hv2 hx hy
    refine ⟨res, ?_, ?_⟩
    · simp only [responder.names.strictly_below, hmine, htheirs, bind_ok, hle, ↓reduceIte, hres]
    · rw [hiff]
      constructor
      · intro hab
        exact ⟨hab, fun he => by have := equiv_length he; omega⟩
      · exact fun h => h.1

/-- RFC 1035 3.2.3: the TYPEs a QTYPE selects. -/
theorem selects_rfc (qtype kind : Std.U16) :
    ∃ r, responder.resolve.selects qtype kind = ok r ∧
      (r = true ↔ Dns.QuestionSelectsType qtype.val kind.val) := by
  unfold responder.resolve.selects responder.resolve.ANY
  simp only [UScalar.eq_equiv]
  unfold Dns.QuestionSelectsType Dns.RRType.any Dns.RRType.mailb Dns.RRType.maila
    Dns.RRType.mb Dns.RRType.mg Dns.RRType.mr Dns.RRType.md Dns.RRType.mf
  split_ifs with h1 h2 h3 <;> refine ⟨_, rfl, ?_⟩ <;> simp at * <;> omega

/-- The size the requestor can take over UDP (`udpResponseLimit`, RFC 1035 4.2.1, RFC 6891 6.2.3): 512 without OPT, and with OPT the offered payload size, at least 512 and at most a datagram's. -/
theorem asked_rfc (q : responder.read.Query) :
    ∃ l, responder.write.asked q = ok l ∧
      l.val = match q.opt with
        | none => 512
        | some o => min (max 512 o.payload.val) Dns.udpMaxPayload := by
  have hudpMax : responder.write.UDP_MAX.val = 65527 := by
    unfold responder.write.UDP_MAX; rfl
  have hudp : Dns.udpMaxPayload = 65527 := by
    unfold Dns.udpMaxPayload; norm_num
  have h512 : (512#usize).val = 512 := rfl
  cases hopt : q.opt with
  | none =>
    refine ⟨512#usize, ?_, h512⟩
    simp [responder.write.asked, hopt]
  | some o =>
    have hcast : (UScalar.cast .Usize o.payload).val = o.payload.val := by scalar_tac
    have hlim : responder.write.asked q =
        (if UScalar.cast .Usize o.payload < 512#usize then ok 512#usize
         else if UScalar.cast .Usize o.payload > responder.write.UDP_MAX
           then ok responder.write.UDP_MAX
           else ok (UScalar.cast .Usize o.payload)) := by
      simp [responder.write.asked, hopt, lift, bind_ok]
    by_cases h1 : UScalar.cast .Usize o.payload < 512#usize
    · have hv : o.payload.val < 512 := by scalar_tac
      refine ⟨512#usize, ?_, ?_⟩
      · simp only [hlim, h1, ↓reduceIte]
      · show (512#usize).val = min (max 512 o.payload.val) Dns.udpMaxPayload
        omega
    · have hx2 : 512 ≤ o.payload.val := by scalar_tac
      by_cases h2 : UScalar.cast .Usize o.payload > responder.write.UDP_MAX
      · have hx : 65527 < o.payload.val := by scalar_tac
        refine ⟨responder.write.UDP_MAX, ?_, ?_⟩
        · simp only [hlim, h1, h2, ↓reduceIte]
        · show responder.write.UDP_MAX.val = min (max 512 o.payload.val) Dns.udpMaxPayload
          omega
      · have hx : o.payload.val ≤ 65527 := by scalar_tac
        refine ⟨UScalar.cast .Usize o.payload, ?_, ?_⟩
        · simp only [hlim, h1, h2, ↓reduceIte]
        · show (UScalar.cast .Usize o.payload).val = min (max 512 o.payload.val) Dns.udpMaxPayload
          omega

/-- The channel a reply goes on bounds its size (`responderLimit`, RFC 1035 4.1.1, 4.2.1 and 4.2.2, RFC 6891 6.2.3 to 6.2.5): over TCP a frame's 65,535 octets; over UDP the size the requestor can take (`asked_rfc`), and no more than the server's own largest payload `own` nor its cap `nocookie` on replies to clients without a cookie (RFC 7873), each at least 512. -/
theorem limit_rfc (on : responder.Transport) (q : responder.read.Query) (own nocookie : Std.U16) :
    ∃ l, responder.write.limit on q own nocookie = ok l ∧
      l.val = match on, q.opt with
        | .Tcp, _ => Dns.tcpMessageLimit
        | .Udp, none => min (min 512 (max 512 own.val)) (max 512 nocookie.val)
        | .Udp, some o => min (min (min (max 512 o.payload.val) Dns.udpMaxPayload) (max 512 own.val))
            (max 512 nocookie.val) := by
  have htcpMax : responder.write.TCP_LIMIT.val = 65535 := by
    unfold responder.write.TCP_LIMIT; rfl
  have htcp : Dns.tcpMessageLimit = 65535 := by
    unfold Dns.tcpMessageLimit; norm_num
  have at512 : ∀ x : Std.U16, ∃ v : Std.Usize,
      (if x < 512#u16 then ok 512#usize else ok (UScalar.cast .Usize x)) = ok v ∧
        v.val = max 512 x.val := by
    intro x
    by_cases h : x < 512#u16
    · have : x.val < 512 := by scalar_tac
      exact ⟨512#usize, by simp only [h, ↓reduceIte], by simp; omega⟩
    · have : 512 ≤ x.val := by scalar_tac
      refine ⟨UScalar.cast .Usize x, by simp only [h, ↓reduceIte], ?_⟩
      have : (UScalar.cast .Usize x).val = x.val := by scalar_tac
      omega
  cases on with
  | Tcp =>
    refine ⟨responder.write.TCP_LIMIT, rfl, ?_⟩
    show responder.write.TCP_LIMIT.val = Dns.tcpMessageLimit
    omega
  | Udp =>
    obtain ⟨a, ha, hav⟩ := asked_rfc q
    obtain ⟨sv, hsv, hsvv⟩ := at512 own
    obtain ⟨cv, hcv, hcvv⟩ := at512 nocookie
    have hoff : ∃ ov : Std.Usize, (if sv < a then ok sv else ok a) = ok ov ∧
        ov.val = min sv.val a.val := by
      by_cases hlt : sv < a
      · have : sv.val < a.val := by scalar_tac
        exact ⟨sv, by simp only [hlt, ↓reduceIte], by omega⟩
      · have : a.val ≤ sv.val := by scalar_tac
        exact ⟨a, by simp only [hlt, ↓reduceIte], by omega⟩
    obtain ⟨ov, hov, hovv⟩ := hoff
    have hlim : responder.write.limit .Udp q own nocookie =
        (if cv < ov then ok cv else ok ov) := by
      simp only [responder.write.limit, ha, hsv, hcv, hov, bind_ok]
    by_cases hlt : cv < ov
    · have : cv.val < ov.val := by scalar_tac
      refine ⟨cv, by rw [hlim]; simp only [hlt, ↓reduceIte], ?_⟩
      cases hopt : q.opt <;> simp only [hopt] at hav ⊢ <;> omega
    · have : ov.val ≤ cv.val := by scalar_tac
      refine ⟨ov, by rw [hlim]; simp only [hlt, ↓reduceIte], ?_⟩
      cases hopt : q.opt <;> simp only [hopt] at hav ⊢ <;> omega

end DnsResponderNames
