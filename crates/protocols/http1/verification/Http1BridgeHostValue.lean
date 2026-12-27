import Http1BridgeIpLiteral
import Http1BridgeUriHost2

/-! # Bridge: `uri::host_value` is `hostValueB`

`uri::host_value` tests that a Host field value is `uri-host [ ":" port ]`
and nothing else (RFC 9110 7.2). `host_value_spec` shows the translation is
`hostPortM` read to the end of the value; here that is `hostValueB`, the
reference's test. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1
open Http1ChunkLine (specBytes)
open Http1Spec Http1Spec.Ref

namespace Http1Bridge

set_option autoImplicit false

theorem hpOf_end (h : Http1Spec.Bytes) (p : Option Http1Spec.Bytes) :
    (hpOf h p).2.2.1 = (h ++ portTail p).length := by
  cases p <;> simp [hpOf, portTail]; omega

/-- The host-and-port reader reads to the end of the input exactly when the
reference reads a host and port that is all of it. -/
theorem hostPortM_whole (s : Http1Spec.Bytes) :
    (match hostPortM s with
      | some q => decide (q.2.2.1 = s.length)
      | none => false) = hostValueB s := by
  unfold hostValueB
  cases hq : hostPortM s with
  | none =>
    cases hs : scanHostPort s with
    | none => rfl
    | some r =>
      obtain ⟨h, p, rest⟩ := r
      cases rest with
      | nil =>
        rw [hostPortM_of_scan ipLitAgrees hs] at hq
        cases hq
      | cons _ _ => rfl
  | some q =>
    by_cases he : q.2.2.1 = s.length
    · obtain ⟨h, p, hs, -, -⟩ := scan_of_hostPortM_full ipLitAgrees hq he
      rw [hs]
      simp [he]
    · simp only [he, decide_false]
      cases hs : scanHostPort s with
      | none => rfl
      | some r =>
        obtain ⟨h, p, rest⟩ := r
        cases rest with
        | nil =>
          exfalso
          have hq' := hostPortM_of_scan ipLitAgrees hs
          rw [hq] at hq'
          obtain ⟨e, -⟩ := scanHostPort_sound hs
          apply he
          rw [Option.some.inj hq', hpOf_end, e, List.append_nil]
        | cons _ _ => rfl

/-- `uri::host_value` on the octets `from..to` is the reference's test of a
Host value. -/
theorem host_value_ref (bytes : Slice U8) (frm stop : Usize) (h1 : frm.val ≤ stop.val)
    (h2 : stop.val ≤ bytes.val.length) :
    http1.uri.host_value bytes frm stop =
      ok (hostValueB (specBytes ((bytes.val.take stop.val).drop frm.val))) := by
  rw [host_value_spec, ← hostPortM_whole]
  have hr : range bytes.val 0 stop.val = bytes.val.take stop.val := by
    unfold range
    rw [ite_eq_left ⟨Nat.zero_le _, h2⟩, List.drop_zero]
  rw [hr]
  have hlen : (specBytes ((bytes.val.take stop.val).drop frm.val)).length =
      stop.val - frm.val := by
    rw [Http1ChunkLine.specBytes_length, List.length_drop, List.length_take]
    omega
  cases hq : hostPortM (specBytes ((bytes.val.take stop.val).drop frm.val)) with
  | none => rfl
  | some q =>
    simp only [hlen]
    congr 1
    apply decide_eq_decide.mpr
    omega

#print axioms hostPortM_whole
#print axioms host_value_ref

end Http1Bridge
