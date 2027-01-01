import FictionetLayerUdp.Groups.connected_ConnectedUdp_Insts_Fictionet_coreLayerLayerIpSendU32LeadingIpSendU32LeadingSendRefusal_wrap_loop
import Library
import UdpLayer.Effect.Connected.HeaderFor
import UdpLayer.Effect.Header

/-! # `ConnectedUdp`'s `wrap`, the one place proofs read it -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp fictionet_interface_datagrams
open connected.ConnectedUdp.Insts.Fictionet_coreLayerLayerIpSendU32LeadingIpSendU32LeadingSendRefusal (wrap wrap_loop)
open UdpLayerRfc (Forwards)

set_option autoImplicit false

namespace UdpEffect

variable {binding : connected.ConnectedUdp} {now : U64} {request : IpSend U32 Leading}
  {out : Slice U8}

/-- `wrap` leaves what it doesn't forward as it was. -/
theorem wrap_kept (kept : ¬ (Forwards binding request ∧ request.options.len.val ≤ request.payload.val ∧
      out.length = 8 + request.payload.val)) :
    wrap binding now request out = ok (binding, out) := by
  have eight := UdpLayerSend.header_val
  obtain ⟨size, sum, total⟩ := Library.ok_of_spec (Usize.add_spec (x := UScalar.cast .Usize request.options.len)
    (y := HEADER) (by scalar_tac))
  obtain ⟨answer, answers, admits⟩ := header_for_effect binding request
  unfold wrap Leading.octets
  simp only [sum, bind_ok]
  split_ifs with long
  · obtain ⟨rest, less, behind⟩ := Library.ok_of_spec (Usize.sub_spec (x := Slice.len out) (y := HEADER) (by scalar_tac))
    simp only [less, lift, bind_ok, answers]
    split_ifs with whole
    · cases admits with
      | refused => simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
      | admitted forwards => exact (kept ⟨forwards, by scalar_tac, by scalar_tac⟩).elim
    · rfl
  · rfl

/-- The loop moves octets eight places towards the front, up to `options`. -/
private theorem wrap_loop_spec (options : Usize) (out : Slice U8) («at» : Usize) (inside : «at».val ≤ options.val)
    (room : options.val + 8 ≤ out.length) :
    ∃ moved, wrap_loop out options «at» = ok moved ∧
      ∀ j, moved.val[j]? = if «at».val ≤ j ∧ j < options.val then out.val[j + 8]? else out.val[j]? := by
  have eight := UdpLayerSend.header_val
  have short := out.property
  rw [wrap_loop]
  by_cases more : «at» < options
  · have more_ : «at».val < options.val := more
    obtain ⟨source, sum, total⟩ := Library.ok_of_spec (Usize.add_spec (x := «at») (y := HEADER) (by scalar_tac))
    obtain ⟨octet, read, is⟩ := Library.ok_of_spec (Slice.index_usize_spec out source (by omega))
    obtain ⟨set_, write, wrote⟩ := Library.ok_of_spec (Slice.update_spec out «at» octet (by omega))
    obtain ⟨next, step, after⟩ := Library.ok_of_spec (Usize.add_spec (x := «at») (y := 1#usize) (by scalar_tac))
    replace after : next.val = «at».val + 1 := after
    obtain ⟨moved, run, moves⟩ := wrap_loop_spec options set_ next (by omega) (by rw [wrote]; simpa using room)
    refine ⟨moved, by simp only [more, ↓reduceIte, sum, read, write, step, bind_ok, run], fun j => ?_⟩
    rw [moves, wrote]
    simp only [Slice.set_val_eq, List.getElem?_set]
    grind
  · have done_ : ¬ «at».val < options.val := more
    exact ⟨out, ite_eq_right more, fun j => (ite_eq_right (by omega)).symm⟩
termination_by options.val - «at».val

/-- In what it forwards the IP options move to the front, and `write_header` writes the eight octets behind them, for the
payload that stays where it is. -/
theorem wrap_forwards (forwards : Forwards binding request) (few : request.options.len.val ≤ request.payload.val)
    (whole : out.length = 8 + request.payload.val) :
    ∃ options header payload : Slice U8, options.val = (out.val.drop 8).take request.options.len.val ∧
      header.length = 8 ∧ header.val ++ payload.val = out.val.drop request.options.len.val ∧
      ∀ wrote written, written.length = 8 →
        connected.ConnectedUdp.write_header binding request options header payload = ok (wrote, written) →
        ∃ wrapped, wrap binding now request out = ok (binding, wrapped) ∧
          wrapped.val = options.val ++ (written.val ++ payload.val) := by
  have eight := UdpLayerSend.header_val
  have long : request.options.len.val + 8 ≤ out.length := by omega
  obtain ⟨rest_, less, behind⟩ := Library.ok_of_spec (Usize.sub_spec (x := Slice.len out) (y := HEADER) (by scalar_tac))
  have is_ : rest_ = UScalar.cast .Usize request.payload := by scalar_tac
  obtain ⟨count, counted⟩ : ∃ count : Usize, UScalar.cast .Usize request.options.len = count := ⟨_, rfl⟩
  have same : count.val = request.options.len.val := by rw [← counted, U8.cast_Usize_val_eq]
  rw [← same] at long ⊢
  obtain ⟨size, sum, total⟩ := Library.ok_of_spec (Usize.add_spec (x := count) (y := HEADER) (by
    rw [eight]; exact long.trans out.property))
  obtain ⟨moved, moves, at_⟩ := wrap_loop_spec count out 0#usize (Nat.zero_le _) long
  have front : moved.val.take count.val = (out.val.drop 8).take count.val := List.ext_getElem? fun j => by grind
  have back : moved.val.drop count.val = out.val.drop count.val := List.ext_getElem? fun j => by grind
  have same_length : moved.length = out.length := by
    have ends := congrArg List.length back
    have starts := congrArg List.length front
    simp only [List.length_take, List.length_drop, Slice.length] at ends starts long ⊢
    omega
  obtain ⟨⟨⟨options, rest⟩, join⟩, split, cut⟩ :=
    Library.ok_of_spec (core.slice.Slice.split_at_mut.spec moved count (by omega))
  simp only [WP.uncurry'_pair] at cut
  obtain ⟨options_length, rest_length, isOptions, isRest, joined⟩ := cut
  obtain ⟨⟨⟨header, payload⟩, join1⟩, split1, cut1⟩ :=
    Library.ok_of_spec (core.slice.Slice.split_at_mut.spec rest HEADER (by omega))
  simp only [WP.uncurry'_pair] at cut1
  obtain ⟨header_length, payload_length, isHeader, isPayload, joined1⟩ := cut1
  refine ⟨options, header, payload, by rw [isOptions, front], by omega,
    by rw [isHeader, isPayload, List.take_append_drop, isRest, back],
    fun wrote written eighth writes => ⟨join (options, join1 (written, payload)), ?_, ?_⟩⟩
  · obtain ⟨_, answers, _ | refused⟩ := header_for_effect binding request
    · unfold wrap Leading.octets
      simp only [counted, sum, less, lift, bind_ok, answers, is_, ↓reduceIte, moves, split, split1, writes, uncurry_apply_pair]
      exact ite_eq_left (show size.val ≤ (Slice.len out).val by rw [Slice.len_val]; omega)
    · exact (refused forwards).elim
  · have inner := joined1 written payload (by omega) payload_length
    rw [(joined options _ options_length (by rw [inner.2, rest_length])).1, inner.1]

end UdpEffect
