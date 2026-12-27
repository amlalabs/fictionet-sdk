import UdpLayer.Effect.Take
import UdpLayer.Lemmas.Sim.TakeAcquiring
import UdpLayer.Lemmas.Rfc.Options
import UdpLayer.Lemmas.Rfc.Sources
import UdpLayer.Effect.Header
import PzProofs

/-! A transport record has a native UDP answer using the storage invariant. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue
open Machines Machines.Calls

set_option autoImplicit false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

private theorem unanswerable_run (src dst : fictionet_core.addresses.Address)
    (dg : fictionet_interface_datagrams.Datagram (Slice U8)) :
    ∃ answer, UdpEffect.UnanswerableRun src dst dg answer := by
  obtain ⟨group, readGroup, _⟩ := group_spec dst
  have sourceRead : ∃ b, not_single_host src dg = ok b := by
    cases src with
    | V4 source =>
      obtain ⟨b, read, _⟩ := nsh_v4 source dg (arrivalOf dg).sourceFacts rfl
      exact ⟨b, read⟩
    | V6 source =>
      obtain ⟨b, read, _⟩ := nsh_v6 source dg (arrivalOf dg).sourceFacts rfl
      exact ⟨b, read⟩
  obtain ⟨_, readSource⟩ := sourceRead
  have run := UdpEffect.not_single_host_to_run readSource
  cases dst with
  | V4 dst => exact ⟨_, .v4 (by simpa only [lift, bind_ok] using readGroup) run⟩
  | V6 dst => exact ⟨_, .v6 (by simpa only [lift, bind_ok] using readGroup) run⟩

theorem take_returns
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hP : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} (hcfg : CfgOk c) {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (hs : Sim mem c s q ups n) (dg : fictionet_interface_datagrams.Datagram (Slice U8)) :
    ∃ out, UdpEffect.TakeRun mem s dg out := by
  by_cases acquiringRecord : dg.specific = .Acquiring
  · obtain ⟨after, taken⟩ :=
      take_acquiring_sim mem hM hP hRows hcfg.min_receive_buffer hs dg acquiringRecord
    exact ⟨(.Done, after), UdpEffect.take_to_run taken.take⟩
  have noAcquisition := acquiring_false acquiringRecord
  obtain ⟨src, dst, addresses⟩ := addresses_total dg
  obtain ⟨bytes, datagram, _⟩ := datagram_total dg
  obtain ⟨addrs, sameIp, _⟩ := arrival_ctx src dst (arrivalOf dg) addresses.from_ip
  let ctx := (arrivalOf dg).ctxAt { receiveBuffer := some c.cap } addrs
  obtain ⟨result, read, facts⟩ := verdict ctx src dst sameIp rfl rfl bytes
  cases result with
  | Err error => exact ⟨_, .bad_header noAcquisition ⟨addresses.call, datagram, read⟩⟩
  | Ok decoded =>
    have headerLen := slice_len_val decoded.octets
    obtain ⟨packet, trim, packetBytes, packetLen⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
        ({ «end» := Slice.len decoded.octets } : core.ops.range.RangeTo Usize) bytes
        (by rw [headerLen]; exact facts.within))
    have lengthFits : (spec decoded.header).length ≤ bytes.val.length := by
      simpa only [octs_length] using facts.length_ok.2
    have decodedLength : decoded.octets.length = (spec decoded.header).length := by
      have length := congrArg List.length facts.bytes
      rw [octs_length, Udp.datagramBytes, List.length_take, octs_length,
        Nat.min_eq_left lengthFits] at length
      exact length
    have packetEq : packet.val = decoded.octets.val := by
      apply octs_inj
      rw [facts.bytes, packetBytes, Udp.datagramBytes, ← List.map_take, headerLen]
      simp only [List.slice, Nat.sub_zero, List.drop_zero]
      rw [decodedLength]
    obtain ⟨checksum, checked, _, _⟩ := facts.checked packet packetEq
    have decodedRun : UdpEffect.TakeDecode dg src dst bytes (.Ok decoded) :=
      ⟨addresses.call, datagram, read⟩
    cases checksum with
    | false => exact ⟨_, .bad_checksum noAcquisition decodedRun trim
        (UdpEffect.checksum_ok_to_run checked)⟩
    | true =>
      obtain ⟨invalid, source, _⟩ :=
        source_invalid_spec src dst dg addrs sameIp (arrivalOf dg).sourceFacts rfl rfl
      cases invalid with
      | true => exact ⟨_, .bad_source noAcquisition decodedRun trim
          ⟨UdpEffect.checksum_ok_to_run checked, UdpEffect.source_invalid_to_run source⟩⟩
      | false =>
        have valid : UdpEffect.TakeValid dg src dst bytes decoded packet :=
          ⟨decodedRun, trim, UdpEffect.checksum_ok_to_run checked,
            UdpEffect.source_invalid_to_run source⟩
        let srcPort := core.num.U16.from_be_bytes decoded.header.source
        let dstPort := core.num.U16.from_be_bytes decoded.header.destination
        have ports : UdpEffect.TakePorts decoded srcPort dstPort :=
          ⟨by simp [srcPort, Pz.u16_get],
            by simp [dstPort, Pz.u16_get]⟩
        have specificRead : ∃ sp, specific dst dg = ok sp := by
          cases dst with
          | V4 dst =>
            obtain ⟨group, readGroup, _⟩ := group4_spec (core.num.U32.from_be_bytes dst)
            exact ⟨_, specific4_read dg dst group readGroup⟩
          | V6 dst => exact ⟨_, specific6_read dg dst⟩
        obtain ⟨sp, readSpecific⟩ := specificRead
        obtain ⟨row, found, matchRow⟩ := find_spec (X := X) mem s dstPort sp src srcPort n hs.count
          (fun i => by
            obtain ⟨value, _, access⟩ := hRows.law.agree s.rows i
            exact ⟨value, access.row⟩)
        have lookup := UdpEffect.TakeLookup.mk ports (UdpEffect.specific_to_run readSpecific)
          (UdpEffect.find_to_run found)
        cases row with
        | none =>
          obtain ⟨silent, answer⟩ := unanswerable_run src dst dg
          cases silent with
          | true => exact ⟨_, .unmatched_silent noAcquisition valid lookup answer⟩
          | false => exact ⟨_, .unmatched_refused noAcquisition valid lookup answer⟩
        | some index =>
          obtain ⟨socket, readSocket, _⟩ := matchRow.takes
          obtain ⟨_, back, access⟩ := hRows.law.agree s.rows index
          have mutable := access.row_mut
          rw [Library.ok_inj (access.row.symm.trans readSocket)] at mutable
          obtain ⟨_, rowAt, _, _⟩ := hs.rows
          obtain ⟨_, _, _, rx⟩ := (rowAt index socket matchRow.below readSocket).rx
          have enough : HEADER.val ≤ packet.length := by
            rw [packetLen, headerLen, decodedLength]
            rw [UdpLayerSend.header_val]
            exact facts.length_ok.1
          obtain ⟨payload, slice, _, _⟩ := ok_of_spec
            (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec
              ({ start := HEADER } : core.ops.range.RangeFrom Usize) packet enough)
          obtain ⟨opts, readOpts, _⟩ := options_in_spec dg
          have header : Udp.parseHeader (octs packet.val) = some (spec decoded.header) := by
            rw [packetBytes]
            simp only [List.slice, Nat.sub_zero, List.drop_zero, List.map_take]
            rw [parseHeader_take _ _ (by rw [headerLen, decodedLength]; exact facts.length_ok.1)]
            exact facts.header
          obtain ⟨checked, readChecked, _⟩ := checksummed_spec packet _ header
          obtain ⟨_, _, pushed⟩ :=
            push_view _ _ _ _ hM hP rx.view
              (UdpBuild.queueMeta dst src srcPort 0#usize 0#usize (.Datagram sp checked (Slice.len opts)))
              opts payload
          exact ⟨_, .matched noAcquisition valid lookup
            (.queued ⟨UdpEffect.options_in_to_run readOpts, UdpEffect.checksummed_to_run readChecked⟩
              mutable (.mk slice (UdpEffect.queue_push_parts_to_run pushed.call)))⟩

end UdpLayerSim
