import Http1Engine.Effect.Returns.DecoderHead

open Aeneas Aeneas.Std Result fictionet_proto_http1 http1.decoder
open Http1EnginePorts Http1EngineRuns
open Http1EngineLengthBody (bind_eq_ok ok_eq_ok)
open Http1Spec Http1Spec.Ref Http1Rfc Http1Rfc.Lines
open Http1BridgeLinesFacts Http1BridgeLines Http1BridgeLinesModel

set_option autoImplicit false

namespace Http1EngineReturns

variable {H L : Usize} {d next : Decoder H L} {st : Step} {seg : Slice U8}

private theorem scan_room (valid : DecoderBounds d) :
    ∀ w n, n ≤ w.length → NoDec (headProfile d) w n → n < H.val := by
  simp only [headProfile]
  split
  · exact (size_request valid).1
  · rename_i side
    intro w n within quiet
    have bound := clt_unsettled_le (respLim (serverLim d.config.limits)) Usize.max w n within quiet
    have need := valid.fits.2.1
    simp only [Http1BridgeDecoder.respNeed, side, Bool.false_eq_true, ↓reduceIte] at need
    dsimp [respLim, serverLim] at bound
    omega

private theorem scan_limit (valid : DecoderBounds d) (pos : PrefixAt d (headProfile d))
    {found taken} (run : d.scan seg d.head_bounds = ok ((found, taken), next)) :
    taken.val ≤ seg.length := by
  have room := scan_room valid
  cases pos with
  | scan spec head tracked stop =>
    rename_i bd q
    rw [head.bounds] at run
    refine head.store.elim (fun direct => ?_) (fun buffered => ?_)
    ·
      refine (scan_in_place spec d seg direct.left direct.right.right room).elim fun _ rest => ?_
      obtain ⟨_, _, report, result⟩ := rest
      cases ok_eq_ok.mp (report.symm.trans run)
      by_cases quiet : (ref (headProfile d) (Http1Bridge.sb seg)).out = .more
      · exact (result.right.right.left quiet).right.left.le
      · exact StopAt.within (stop _ _ _ _ _ (result.right.right.right quiet).right.right.right.right) result.left
    ·
      refine buffered.elim fun buf fill => ?_
      refine fill.elim fun filled stored => ?_
      refine (scan_buffered spec d seg q buf
        filled stored.left stored.right.left
        head.nodec room stored.right.right).elim fun _ rest => ?_
      obtain ⟨_, _, report, result⟩ := rest
      cases ok_eq_ok.mp (report.symm.trans run)
      exact result.left

theorem head_count (valid : DecoderBounds d) (ready : HeadReady d)
    (head : d.state = .Head) (run : d.step seg = ok (st, next)) :
    st.consumed.val ≤ seg.length := by
  have call := step_in_head d seg head run
  rw [Http1DecoderBody.head_eq] at call
  obtain ⟨rest, tail, val⟩ := Http1Bridge.tail_spec seg 0#usize
  have same : rest = seg := slice_eq (by rw [val]; rfl)
  subst rest
  simp only [tail, bind_ok] at call
  obtain ⟨_, _, call⟩ := bind_eq_ok.mp call
  split at call
  · cases ok_eq_ok.mp call
    simp
  refine (bind_eq_ok.mp call).elim fun input result => ?_
  obtain ⟨⟨found, taken⟩, scanned⟩ := input
  obtain ⟨scan, call⟩ := result
  have small := scan_limit valid (ready head) scan
  simp only [uncurry_apply_pair] at call
  obtain ⟨_, _, call⟩ := bind_eq_ok.mp call
  simp only [lift, Http1DecoderBody.usize_wadd_zero, bind_ok] at call
  obtain ⟨_, _, call⟩ := bind_eq_ok.mp call
  split at call
  · cases ok_eq_ok.mp call
    exact small
  split at call
  · obtain ⟨⟨d', o⟩, done, result⟩ := bind_eq_ok.mp call
    cases ok_eq_ok.mp result
    rw [head_done_consumed _ _ _ _ (.inl done)]
    exact small
  · obtain ⟨⟨d', o⟩, done, result⟩ := bind_eq_ok.mp call
    cases ok_eq_ok.mp result
    rw [head_done_consumed _ _ _ _ (.inr done)]
    exact small

end Http1EngineReturns
