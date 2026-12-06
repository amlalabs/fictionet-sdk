import UdpLayer.Inv.Sim
import UdpLayer.Lemmas.Rfc.SendQueue
import UdpLayer.Lemmas.Send
import UdpLayer.Effect.EmitFragment
import UdpLayer.Effect.MetaOptions
import UdpLayer.Effect.QueueFront
import UdpLayer.Effect.SendProgress
import UdpLayer.Effect.UdpAddresses
import UdpWritePrefix
import Table

/-! # `emit_fragment` and `send_progress` answer in every state `Sim` relates

`emit_fragment_answers`: whatever fragment and output the caller passes,
`Udp::emit_fragment` answers, so it never panics, in a state `Sim` relates to
a reading. The chosen socket, if there is one, is one of the rows, so `Sim`
gives its send queue's view: the front datagram's data lies in the payload and
is as long as its entry says, and the datagram fits UDP's length. So the
datagram's length, the room left in it, the octets copied and the next
fragment's offset all stay in range, and the turn past the socket does too.

`send_progress_answers`: `Udp::send_progress` answers in every state whose
rows read back what is written. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue

set_option autoImplicit false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- `Usize` holds every UDP length. -/
theorem usize_holds_udp_lengths : 65535 ≤ Usize.max := by scalar_tac

/-- The place past a row below the count is a `Usize`. -/
theorem next_place_fits (at_ n : Usize) (h : at_.val < n.val) : at_.val + (1#usize).val ≤ Usize.max := by
  scalar_tac

/-- `send_progress` answers. -/
theorem send_progress_answers (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (s : Udp X M P R AD) : ∃ o, Udp.send_progress mem s = ok o := by
  obtain ⟨o, back, at_⟩ := hRows.law.agree s.rows s.chosen
  rcases o with _ | socket
  · exact ⟨_, (send_progress_effect mem s _).mpr (.noRow at_.row)⟩
  · exact ⟨_, (send_progress_effect mem s _).mpr (.socket at_.row)⟩

/-- `emit_fragment` answers in every state `Sim` relates, for every fragment
and output. -/
theorem emit_fragment_answers (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (hs : Sim mem c s q ups n) (fragment : SendProgress) (out : Slice U8) :
    ∃ r, Udp.emit_fragment mem s fragment out = ok r := by
  have answers : ∀ {r}, EmitFragmentRun mem s fragment out r →
      ∃ r, Udp.emit_fragment mem s fragment out = ok r :=
    fun run => ⟨_, (emit_fragment_effect mem s fragment out _).mpr run⟩
  obtain ⟨o, back, at_⟩ := hRows.law.agree s.rows s.chosen
  rcases o with _ | socket
  · exact answers (.noRow at_.row_mut)
  have row := at_.row_mut
  -- The chosen socket is one of the rows, so `Sim` gives its send queue.
  have hlt : s.chosen.val < n.val := by
    refine Nat.lt_of_not_le fun hge => ?_
    have hnone := hRows.past s.rows n s.chosen hs.count hge
    rw [at_.row] at hnone
    simp at hnone
  obtain ⟨g, hrows, -, -⟩ := hs.rows
  obtain ⟨es, met, pay, htx⟩ := (hrows s.chosen socket hlt at_.row).tx
  have hv := htx.view
  cases es with
  | nil =>
    have hz : socket.tx.len = 0#usize := UScalar.eq_of_val_eq (by rw [hv.len]; rfl)
    exact answers (.refused row (.empty ((front_effect _ _ _ _ _ _).mpr (.empty hz))))
  | cons m es =>
    have front := front_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      mem.coreconvertAsMutSelf_PayloadSliceU8Inst hv
    -- The front datagram stands for a send: an outbound entry that fits UDP's length.
    obtain ⟨p, hsend⟩ : ∃ p, SendOf c pay.val m p := by
      have hsends := htx.sends
      generalize g s.chosen.val = l at hsends
      cases hsends with
      | cons h _ => exact ⟨_, h⟩
    obtain ⟨ob, hob⟩ := hsend.outbound
    have hent := hob.entry
    have hfits := hsend.fits
    simp only [Udp.maxLength] at hfits
    have hHv : HEADER.val = 8 := UdpLayerSend.header_val
    have hmax := usize_holds_udp_lengths
    obtain ⟨length, length_, hlenv⟩ := TableProofs.ok_of_spec
      (Usize.add_spec (x := HEADER) (y := m.len) (by omega))
    by_cases past : fragment.offset ≥ length
    · exact answers (.refused row (.past front length_ past))
    by_cases e0 : out.length = 0
    · exact answers (.refused row (.nothing front length_ past (by simp [e0])))
    have nonempty : core.slice.Slice.is_empty out = ok false := by simp [e0]
    have hpast : ¬ length.val ≤ fragment.offset.val := past
    obtain ⟨room, left, hroomv⟩ := TableProofs.ok_of_spec
      (Usize.sub_spec (x := length) (y := fragment.offset) (by omega))
    have hroom := hroomv.1
    have hlen_out : (Slice.len out).val = out.length := by simp only [Slice.len_val]
    by_cases over : Slice.len out > room
    · exact answers (.refused row (.long front length_ past nonempty left over))
    have within : Within fragment out length := .mk past nonempty left over
    have hover : ¬ room.val < (Slice.len out).val := over
    -- The front datagram's data: as long as its entry says.
    have hne : socket.tx.len ≠ 0#usize := by
      intro h
      have := hv.len
      rw [h] at this
      simp at this
    have hst : socket.tx.start.val < met.length := hv.start
    have h0 := hv.slots 0 (by simp)
    rw [Nat.add_zero, Nat.mod_eq_of_lt hst, List.getElem?_eq_getElem hst, Option.some.injEq] at h0
    have hmeq : met.val[socket.tx.start.val]'hst = m := h0
    have hfit : m.offset.val + m.len.val ≤ pay.length :=
      UdpRing.layout_bounds hv.layout (UdpQueue.run m) (List.mem_map.2 ⟨m, List.mem_cons_self, rfl⟩)
    obtain ⟨d, data, hdv⟩ := front_data_spec mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      mem.coreconvertAsMutSelf_PayloadSliceU8Inst socket.tx met pay hv.hmeta hv.hpay hne hst
      (by rw [hmeq]; exact hfit) (by rw [hmeq, options_eq]; simp [optionsOf, hent])
    rw [hmeq] at hdv
    have hdl : d.length = m.len.val := by
      have hfit' : m.offset.val + m.len.val ≤ pay.val.length := hfit
      show d.val.length = _
      rw [hdv]
      simp only [List.length_take, List.length_drop]
      omega
    by_cases start : fragment.offset = 0#usize
    · -- The first fragment: the UDP header and the data that fits.
      by_cases short : Slice.len out < HEADER
      · exact answers (.refused row (.short front length_ within data start short))
      have addresses := UdpEffect.udp_addresses_eq fragment.source m.remote
      rcases o2 : UdpEffect.udpAddressesOf fragment.source m.remote with _ | a
      · rw [o2] at addresses
        exact answers (.refused row (.families front length_ within data start short addresses))
      rw [o2] at addresses
      obtain ⟨out', prefix_⟩ :=
        UdpDatagram.write_prefix_total a (sourcePort socket m) m.port d out
      have wrote : Wrote mem socket m fragment out out' := .first data start short addresses prefix_
      have hz : fragment.offset.val = 0 := by rw [start]; rfl
      have hbound : out'.length ≤ Usize.max := out'.property
      have hlen_out' : (Slice.len out').val = out'.length := by simp only [Slice.len_val]
      obtain ⟨offset, next, -⟩ := TableProofs.ok_of_spec
        (Usize.add_spec (x := fragment.offset) (y := Slice.len out') (by omega))
      by_cases whole : offset = length
      · obtain ⟨q', pop, -⟩ := pop_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
          mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
          mem.coreconvertAsMutSelf_PayloadSliceU8Inst hv
        obtain ⟨turn, turn_, -⟩ := TableProofs.ok_of_spec
          (Usize.add_spec (x := s.chosen) (y := 1#usize) (next_place_fits s.chosen n hlt))
        exact answers (.last row front length_ within wrote next whole pop turn_)
      · exact answers (.more row front length_ within wrote next whole)
    · -- A later fragment: the data from its offset on.
      by_cases inside : fragment.offset < HEADER
      · exact answers (.refused row (.inHeader front length_ within data start inside))
      have hin : ¬ fragment.offset.val < HEADER.val := inside
      obtain ⟨first, from_, hfirstv⟩ := TableProofs.ok_of_spec
        (Usize.sub_spec (x := fragment.offset) (y := HEADER) (by omega))
      have hfirst := hfirstv.1
      obtain ⟨last, to_, hlastv⟩ := TableProofs.ok_of_spec
        (Usize.add_spec (x := first) (y := Slice.len out) (by omega))
      obtain ⟨piece, index, -, hpiece⟩ := TableProofs.ok_of_spec
        (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
          ({ start := first, «end» := last } : core.ops.range.Range Usize) d
          (by show first.val ≤ last.val; omega)
          (by show last.val ≤ d.length; omega))
      dsimp only at hpiece
      obtain ⟨out', copy, hout'⟩ := TableProofs.ok_of_spec
        (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 out piece (by omega))
      subst hout'
      have wrote : Wrote mem socket m fragment out out' :=
        .later data start inside from_ to_ (by exact index) copy
      obtain ⟨offset, next, -⟩ := TableProofs.ok_of_spec
        (Usize.add_spec (x := fragment.offset) (y := Slice.len out') (by
          have hlen_out' : (Slice.len out').val = out'.length := by simp only [Slice.len_val]
          omega))
      by_cases whole : offset = length
      · obtain ⟨q', pop, -⟩ := pop_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
          mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
          mem.coreconvertAsMutSelf_PayloadSliceU8Inst hv
        obtain ⟨turn, turn_, -⟩ := TableProofs.ok_of_spec
          (Usize.add_spec (x := s.chosen) (y := 1#usize) (next_place_fits s.chosen n hlt))
        exact answers (.last row front length_ within wrote next whole pop turn_)
      · exact answers (.more row front length_ within wrote next whole)

end UdpLayerSim
