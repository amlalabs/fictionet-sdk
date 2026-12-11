import RfcFormTcpCalls
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import StorageLaws
import TcpProtoSpec.Cubic
import FictionetInterfaceDatagrams.Groups.DatagramSharedASliceU8_addresses
import LayerRfc
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import RttProofs
import Sockets.Spec.Core
import TcpLayer.Effect.Arrive.SegOf
import TcpLayer.Effect.Tcp.HostWalks
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Arrive.RecoveryAckedFrame
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Dispatch.AcceptSynZero
import TcpLayer.Lemmas.Host.SendOfOwedOk
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Top.CallForm.OwedEncodes
import TcpLayer.Top.CallForm.PseudoHeaderOnesSumSwap
import TcpLayer.Top.CallForm.ReportClosed
import TcpLayer.Top.CallForm.PrepareClosed
import TcpLayer.Top.CallForm.ClockLog
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Tcp.Constants
import TcpLayer.Effect.Tcp.TakeWithCe
import DatagramsInterface.Effect.DatagramAddresses
import DatagramsInterface.Lemmas.Read
import TcpLayer.Effect.Tcp.EndsOf
import TcpLayer.Effect.Tcp.NetworkOf
import TcpLayer.Effect.Tcp.SendOfOwed
import TcpLayer.Effect.Tcp.SendOfWith
import TcpLayer.Effect.Tcp.LayerDeferred
import TcpLayer.Effect.Tcp.LayerEmit
import TcpLayer.Effect.Tcp.LayerPrepare
import TcpLayer.Effect.Tcp.LayerUnblocked
import TcpLayer.Effect.Tcp.LayerWake
import TcpLayer.Effect.Tcp.OweWithTs
import TcpLayer.Effect.Tcp.TakeOwed
import TcpLayer.Effect.Tcp.TakesArrive
import TcpLayer.Effect.Tcp.TakesPull
import TcpLayer.Effect.Tcp.UnsentChosen
import TcpLayer.Effect.Tcp.WriteReset
import TcpLayer.Effect.Tcp.OwedWireLen
import TcpLayer.Effect.Tcp.WriteChosen
import TcpLayer.Effect.Tcp.DeferredChosen
import TcpLayer.Effect.Tcp.ChooseLen
import TcpLayer.Effect.Tcp.ClearDeferred
import TcpLayer.Effect.Tcp.Earliest
import TcpLayer.Lemmas.Cookie.NoKeyTactic
import TcpLayer.Top.CallForm.CookieClosedRows
import LayerDeferred

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTop

open TcpLayerArrive (bind_ok_inv ok_inj)
open TcpLayerAcceptable (ok_of_spec)

private theorem dg_addresses_ok (d : fictionet_interface_datagrams.Datagram (Slice U8)) :
    ∃ src dst net,
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses d = ok (src, dst) ∧
      network_of src dst = ok (some net) ∧
      (toAddrN src) = (if decide ((d.packet.val.headD 0#u8).val / 16 = 6) then
          AddressesRoutes.Address.v6 (BitVec.ofNat 128 (BitVec.fromBEBytes
            (if 24 ≤ d.packet.val.length then ((d.packet.val.drop 8).take 16).map UScalar.bv
             else List.replicate 16 0#8)).toNat)
        else
          AddressesRoutes.Address.v4 (BitVec.ofNat 32 (BitVec.fromBEBytes
            (if 16 ≤ d.packet.val.length then ((d.packet.val.drop 12).take 4).map UScalar.bv
             else List.replicate 4 0#8)).toNat)) ∧
      (toAddrN dst) = (if decide ((d.packet.val.headD 0#u8).val / 16 = 6) then
          AddressesRoutes.Address.v6 (BitVec.ofNat 128 (BitVec.fromBEBytes
            (if 40 ≤ d.packet.val.length then ((d.packet.val.drop 24).take 16).map UScalar.bv
             else List.replicate 16 0#8)).toNat)
        else
          AddressesRoutes.Address.v4 (BitVec.ofNat 32 (BitVec.fromBEBytes
            (if 20 ≤ d.packet.val.length then ((d.packet.val.drop 16).take 4).map UScalar.bv
             else List.replicate 4 0#8)).toNat)) ∧
      ((∃ a b, src = .V4 a ∧ dst = .V4 b ∧
          net = .V4 (core.num.U32.from_be_bytes a) (core.num.U32.from_be_bytes b)) ∨
       (∃ a b, src = .V6 a ∧ dst = .V6 b ∧
          net = .V6 (core.num.U128.from_be_bytes a) (core.num.U128.from_be_bytes b))) := by
  have h40 := usize_max_ge_40
  have hzero_map : ∀ k, (List.replicate k (0#u8 : U8)).map UScalar.bv = List.replicate k 0#8 := by
    intro k; simp [List.map_replicate]
  by_cases hdiv6 : (d.packet.val.headD 0#u8).val / 16 = 6
  · have hflag : fictionet_interface_datagrams.DatagramSharedASliceU8.has_ipv6_header d = ok true := by
      rw [DatagramsEffect.datagram_has_ipv6_header_eq]
      simp only [DatagramsEffect.datagramIsIpv6, hdiv6, decide_true]
    obtain ⟨a, ha_run, hav⟩ := DatagramsInterface.sixteen_run_val d.packet 8#usize (by simp; omega)
    obtain ⟨a1, ha1_run, ha1v⟩ := DatagramsInterface.sixteen_run_val d.packet 24#usize (by simp; omega)
    refine ⟨.V6 a, .V6 a1, .V6 (core.num.U128.from_be_bytes a) (core.num.U128.from_be_bytes a1),
      DatagramsEffect.datagram_addresses_of_run (.v6 hflag ha_run ha1_run),
      by simp [TcpEffect.network_of_eq, lift], ?_, ?_, Or.inr ⟨a, a1, rfl, rfl, rfl⟩⟩
    · simp only [hdiv6, decide_true, ↓reduceIte]
      have hmap : a.val.map UScalar.bv =
          if 24 ≤ d.packet.val.length then ((d.packet.val.drop 8).take 16).map UScalar.bv
          else List.replicate 16 0#8 := by
        rw [hav]; by_cases hlen : 24 ≤ d.packet.val.length <;> simp [hlen, hzero_map, Slice.length]
      simp only [u128_from_be_bv]
      exact congrArg (fun x => AddressesRoutes.Address.v6 (BitVec.ofNat 128 (BitVec.fromBEBytes x).toNat)) hmap
    · simp only [hdiv6, decide_true, ↓reduceIte]
      have hmap : a1.val.map UScalar.bv =
          if 40 ≤ d.packet.val.length then ((d.packet.val.drop 24).take 16).map UScalar.bv
          else List.replicate 16 0#8 := by
        rw [ha1v]; by_cases hlen : 40 ≤ d.packet.val.length <;> simp [hlen, hzero_map, Slice.length]
      simp only [u128_from_be_bv]
      exact congrArg (fun x => AddressesRoutes.Address.v6 (BitVec.ofNat 128 (BitVec.fromBEBytes x).toNat)) hmap
  · have hflag : fictionet_interface_datagrams.DatagramSharedASliceU8.has_ipv6_header d = ok false := by
      rw [DatagramsEffect.datagram_has_ipv6_header_eq]
      simp only [DatagramsEffect.datagramIsIpv6, hdiv6, decide_false]
    obtain ⟨a, ha_run, hav⟩ := DatagramsInterface.four_run_val d.packet 12#usize (by simp; omega)
    obtain ⟨a1, ha1_run, ha1v⟩ := DatagramsInterface.four_run_val d.packet 16#usize (by simp; omega)
    refine ⟨.V4 a, .V4 a1, .V4 (core.num.U32.from_be_bytes a) (core.num.U32.from_be_bytes a1),
      DatagramsEffect.datagram_addresses_of_run (.v4 hflag ha_run ha1_run),
      by simp [TcpEffect.network_of_eq, lift], ?_, ?_, Or.inl ⟨a, a1, rfl, rfl, rfl⟩⟩
    · simp only [hdiv6, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hmap : a.val.map UScalar.bv =
          if 16 ≤ d.packet.val.length then ((d.packet.val.drop 12).take 4).map UScalar.bv
          else List.replicate 4 0#8 := by
        rw [hav]; by_cases hlen : 16 ≤ d.packet.val.length <;> simp [hlen, hzero_map, Slice.length]
      simp only [u32_from_be_bv]
      exact congrArg (fun x => AddressesRoutes.Address.v4 (BitVec.ofNat 32 (BitVec.fromBEBytes x).toNat)) hmap
    · simp only [hdiv6, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hmap : a1.val.map UScalar.bv =
          if 20 ≤ d.packet.val.length then ((d.packet.val.drop 16).take 4).map UScalar.bv
          else List.replicate 4 0#8 := by
        rw [ha1v]; by_cases hlen : 20 ≤ d.packet.val.length <;> simp [hlen, hzero_map, Slice.length]
      simp only [u32_from_be_bv]
      exact congrArg (fun x => AddressesRoutes.Address.v4 (BitVec.ofNat 32 (BitVec.fromBEBytes x).toNat)) hmap

private theorem owed_rstFormOk (sg : arrive.Seg) (s_in : TcpProtoSpec.Segment) (rep : arrive.Reply)
    (o : Owed)
    (hseq : s_in.header.seq = UInt32.ofNat sg.seq.val)
    (hack : s_in.header.ack = UInt32.ofNat sg.ack.val)
    (hf : s_in.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val)
    (ht : sg.text.val = s_in.data.length) (hlt : sg.text.val < 4294967296)
    (hrst : s_in.header.flags.rst = false)
    (hrep : arrive.reset_for sg = ok rep)
    (hports : UInt16.ofNat o.ends.local_port.val = s_in.header.dstPort ∧
      UInt16.ofNat o.ends.remote_port.val = s_in.header.srcPort)
    (howed : match rep with
      | .None => False
      | .Advise => False
      | .Reset q => o.seq = q ∧ o.ack = 0#u32 ∧ o.flags = arrive.RST
      | .ResetAck a => o.seq = 0#u32 ∧ o.ack = a ∧ o.flags = (arrive.RST ||| arrive.ACK)) :
    TcpProtoSpec.RstFormOk s_in (owedSentSeg o) := by
  obtain ⟨rep', hrep', _, hrf_ack, hrf_noack⟩ :=
    TcpLayerDispatch.reset_for_spec sg s_in hseq hf ht hlt
  rw [hrep] at hrep'
  obtain rfl := ok_inj hrep'
  have hsame := TcpProtoSpec.WireRoundTrip.sent_same (netOf o.ends.network) (owedBaseSeg o)
  obtain ⟨-, -, hsp, hdp, hsq, hak, hfl, -, -, -⟩ := hsame
  change (owedSentSeg o).header.srcPort = UInt16.ofNat o.ends.local_port.val at hsp
  change (owedSentSeg o).header.dstPort = UInt16.ofNat o.ends.remote_port.val at hdp
  change (owedSentSeg o).header.seq = UInt32.ofNat o.seq.val at hsq
  change (owedSentSeg o).header.ack = UInt32.ofNat o.ack.val at hak
  change (owedSentSeg o).header.flags = TcpProtoSpec.Flags.ofNat o.flags.val at hfl
  unfold TcpProtoSpec.RstFormOk
  cases ha : s_in.header.flags.ack with
  | true =>
    have e := hrf_ack hrst ha; subst e
    obtain ⟨h1, -, h3⟩ := howed
    have hfl' : (owedSentSeg o).header.flags = TcpProtoSpec.Flags.ofNat 4 := by
      rw [hfl, h3]; simp [arrive.RST_eq]
    refine ⟨hsp.trans hports.1, hdp.trans hports.2, by rw [hfl']; rfl, by rw [hfl']; rfl,
      by rw [hfl']; rfl, by rw [hfl']; rfl, by rw [hfl']; rfl, ?_⟩
    simp only [↓reduceIte]
    exact ⟨by rw [hfl']; rfl, by rw [hsq, h1, hack]⟩
  | false =>
    obtain ⟨a, e, ha_eq⟩ := hrf_noack hrst ha; subst e
    obtain ⟨h1, h2, h3⟩ := howed
    have hfl' : (owedSentSeg o).header.flags = TcpProtoSpec.Flags.ofNat 20 := by
      rw [hfl, h3]; simp [arrive.RST_eq, arrive.ACK_eq, UScalar.val_or]
    refine ⟨hsp.trans hports.1, hdp.trans hports.2, by rw [hfl']; rfl, by rw [hfl']; rfl,
      by rw [hfl']; rfl, by rw [hfl']; rfl, by rw [hfl']; rfl, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨by rw [hfl']; rfl, by rw [hsq, h1]; rfl, by rw [hak, h2, ha_eq]⟩

variable {M Bf Rn Rw Ow : Type}

private theorem owe_push_spec {mem : memory.Memory M Bf Rn Rw Ow}
    (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    {cap : Nat} {s : Tcp M Bf Rn Rw Ow} {q : List TcpProtoSpec.HostCalls.QueuedReply}
    (hq : QueueMatch lw cap s q) (hlt : s.owed_len.val < cap) (ends : conn.Ends)
    (rep : arrive.Reply) (hne : rep ≠ .None)
    (ts_present : Bool) (ts_val ts_ecr : U32)
    (arr : TcpProtoSpec.HostForm.Arriving)
    (hdest : arr.destination = localAddrOf ends.network)
    (hsrc : arr.source = remoteAddrOf ends.network)
    (quiet : rep ≠ .Advise := by nofun) :
    ∃ (s' : Tcp M Bf Rn Rw Ow) (o : Owed),
      Tcp.owe_with_ts mem s ends rep 0#u8 none ts_present ts_val ts_ecr = ok s' ∧
      o.ends = ends ∧
      (match rep with
        | .None => False
        | .Advise => False
        | .Reset sq => o.seq = sq ∧ o.ack = 0#u32 ∧ o.flags = arrive.RST
        | .ResetAck ak => o.seq = 0#u32 ∧ o.ack = ak ∧ o.flags = (arrive.RST ||| arrive.ACK)) ∧
      QueueMatch lw cap s' (q ++ [.reply arr (owedSentSeg o) (owedBytes o)]) ∧
      s'.rows = s.rows ∧ s'.reports_owed = s.reports_owed ∧
      s'.deferred_mask = s.deferred_mask ∧ s'.clock = s.clock := by
  obtain ⟨back, hmut, hback⟩ := lw.as_mut s.owed
  have hnot : ¬ (s.owed_len >= Slice.len (lw.view s.owed)) := by
    intro hge; have : (Slice.len (lw.view s.owed)).val ≤ s.owed_len.val := hge
    rw [Slice.len_val, hq.cap_eq] at this; omega
  have hroom : s.owed_len < Slice.len (lw.view s.owed) := by
    have := hnot; simp only [ge_iff_le, not_le] at this; exact this
  have hsum_le : s.owed_start.val + s.owed_len.val ≤ UScalar.max .Usize := by
    rw [usize_max_eq]; have := hq.start_lt; have := hq.cap_add; omega
  obtain ⟨at0, hat0, hat0v⟩ := ok_of_spec (UScalar.add_spec (x := s.owed_start) (y := s.owed_len) hsum_le)
  have hmod : ∃ at1, (if at0 >= Slice.len (lw.view s.owed) then at0 - Slice.len (lw.view s.owed) else ok at0) = ok at1 ∧
      at1.val = (s.owed_start.val + s.owed_len.val) % cap ∧ at1.val < (lw.view s.owed).length := by
    by_cases hge : at0 >= Slice.len (lw.view s.owed)
    · simp only [hge, ↓reduceIte]
      have hge' : cap ≤ at0.val := by
        have : (Slice.len (lw.view s.owed)).val ≤ at0.val := hge
        rwa [Slice.len_val, hq.cap_eq] at this
      obtain ⟨at1, hat1, hat1v⟩ := ok_of_spec (UScalar.sub_spec (x := at0)
        (y := Slice.len (lw.view s.owed)) (by rw [Slice.len_val, hq.cap_eq]; exact hge'))
      refine ⟨at1, hat1, ?_, ?_⟩
      · rw [hat1v.1, Slice.len_val, hq.cap_eq, hat0v]
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by have := hq.start_lt; omega)]
      · rw [hat1v.1, Slice.len_val, hq.cap_eq]; have := hq.start_lt; omega
    · simp only [hge, ↓reduceIte]
      have hlt' : at0.val < cap := by
        have : ¬ (Slice.len (lw.view s.owed)).val ≤ at0.val := hge
        rw [Slice.len_val, hq.cap_eq] at this; omega
      refine ⟨at0, rfl, ?_, by rw [hq.cap_eq]; exact hlt'⟩
      rw [hat0v, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨at1, hat1, hat1m, hat1_lt⟩ := hmod
  obtain ⟨len1, hlen1, hlen1v⟩ := ok_of_spec (UScalar.add_spec (x := s.owed_len) (y := 1#usize)
    (by rw [usize_max_eq]; have := hq.cap_add; simp; omega))
  have finish_push : ∀ (o : Owed),
      o.ends = ends →
      (match rep with
        | .None => False
        | .Advise => False
        | .Reset sq => o.seq = sq ∧ o.ack = 0#u32 ∧ o.flags = arrive.RST
        | .ResetAck ak => o.seq = 0#u32 ∧ o.ack = ak ∧ o.flags = (arrive.RST ||| arrive.ACK)) →
      o.syn_mss = 0#u16 →
      ∀ (places1 : Slice Owed), Slice.update (lw.view s.owed) at1 o = ok places1 →
      QueueMatch lw cap { s with owed := back places1, owed_len := len1 }
        (q ++ [.reply arr (owedSentSeg o) (owedBytes o)]) := by
    intro o ho_ends _ ho_mss places1 hupd
    obtain ⟨p1', hp1', hp1'v⟩ := ok_of_spec (Slice.update_spec (lw.view s.owed) at1 o hat1_lt)
    rw [hupd] at hp1'; obtain rfl := ok_inj hp1'
    have hlen_p1 : places1.length = (lw.view s.owed).length := by
      simp [Slice.length, hp1'v]
    have hv : lw.view (back places1) = places1 := hback places1 hlen_p1
    have hvp : (lw.view (back places1)).val = (lw.view s.owed).val.set at1.val o := by
      rw [hv, hp1'v]; simp [Slice.set, Slice.setAtNat]
    refine
      { cap_eq := by rw [hv, hlen_p1, hq.cap_eq]
        cap_pos := hq.cap_pos
        cap_add := hq.cap_add
        start_lt := hq.start_lt
        len_le := by dsimp only; simp at hlen1v; omega
        q_len := by dsimp only; simp [hq.q_len, hlen1v]
        entry := fun k hk => ?_
        syn_mss := fun k hk o' got => ?_ }
    have hk_le : k ≤ q.length := by simp at hk; omega
    by_cases hkq : k < q.length
    · have hne_idx : (s.owed_start.val + k) % cap ≠ at1.val := by
        rw [hat1m]
        exact mod_add_ne hq.start_lt (by rw [← hq.q_len]; exact hkq) hlt
      have hget_q : (q ++ [.reply arr (owedSentSeg o) (owedBytes o)])[k] = q[k] :=
        List.getElem_append_left hkq
      have hget_v : (lw.view (back places1)).val[(s.owed_start.val + k) % cap]'(by show _ < (lw.view (back places1)).length; rw [hv, hlen_p1, hq.cap_eq]; exact Nat.mod_lt _ hq.cap_pos) =
          (lw.view s.owed).val[(s.owed_start.val + k) % cap]'(by show _ < (lw.view s.owed).length; rw [hq.cap_eq]; exact Nat.mod_lt _ hq.cap_pos) := by
        simp only [hvp, List.getElem_set_ne (Ne.symm hne_idx)]
      simp only [hget_q, hget_v]
      exact hq.entry k hkq
    · have hkeq : k = q.length := by omega
      subst hkeq
      have hget_q : (q ++ [.reply arr (owedSentSeg o) (owedBytes o)])[q.length] = .reply arr (owedSentSeg o) (owedBytes o) := by
        simp
      have hidx_eq : (s.owed_start.val + q.length) % cap = at1.val := by
        rw [hq.q_len, hat1m]
      have hget_v : (lw.view (back places1)).val[(s.owed_start.val + q.length) % cap]'(by show _ < (lw.view (back places1)).length; rw [hv, hlen_p1, hq.cap_eq]; exact Nat.mod_lt _ hq.cap_pos) = o := by
        simp only [hvp, hidx_eq, List.getElem_set_self]
      exact ⟨arr, owedSentSeg o, owedBytes o, hget_q, by simp [hget_v], by simp [hget_v],
        by simp [hget_v, ho_ends, hdest], by simp [hget_v, ho_ends, hsrc]⟩
    · -- syn_mss: the old items keep theirs, the new one has none
      change (lw.view (back places1)).val[(s.owed_start.val + k) % cap]? = some o' at got
      have hk_le : k ≤ q.length := by simp at hk; omega
      by_cases hkq : k < q.length
      · have hne_idx : (s.owed_start.val + k) % cap ≠ at1.val := by
          rw [hat1m]
          exact mod_add_ne hq.start_lt (by rw [← hq.q_len]; exact hkq) hlt
        rw [hvp, List.getElem?_set_ne (Ne.symm hne_idx)] at got
        exact hq.syn_mss k hkq o' got
      · have hkeq : k = q.length := by omega
        subst hkeq
        have hidx_eq : (s.owed_start.val + q.length) % cap = at1.val := by
          rw [hq.q_len, hat1m]
        rw [hvp, hidx_eq, List.getElem?_set_self (by simpa [Slice.length] using hat1_lt)] at got
        cases got
        exact ho_mss
  cases rep with
  | None => exact absurd rfl hne
  | Advise => exact absurd rfl quiet
  | Reset sq =>
    dsimp only
    let o : Owed :=
      { ends := ends, seq := sq, ack := 0#u32, flags := arrive.RST, syn_mss := 0#u16, tos := 0#u8, hop_limit := none,
        ts_present := ts_present, ts_val := ts_val, ts_ecr := ts_ecr }
    obtain ⟨places1, hupd, -⟩ := ok_of_spec (Slice.update_spec (lw.view s.owed) at1 o hat1_lt)
    refine ⟨_, o, (TcpEffect.owe_with_ts_effect mem s ends _ 0#u8 none ts_present ts_val ts_ecr _).mpr
      (.reset (r := (true, { s with owed := back places1, owed_len := len1 })) rfl
        (.queued hmut hroom hat0 (by unfold TcpEffect.wrapAt; exact hat1) hupd hlen1)),
      rfl, ⟨rfl, rfl, rfl⟩, finish_push o rfl ⟨rfl, rfl, rfl⟩ rfl places1 hupd, rfl, rfl, rfl, rfl⟩
  | ResetAck ak =>
    dsimp only
    let o : Owed :=
      { ends := ends, seq := 0#u32, ack := ak, flags := arrive.RST ||| arrive.ACK, syn_mss := 0#u16, tos := 0#u8, hop_limit := none,
        ts_present := ts_present, ts_val := ts_val, ts_ecr := ts_ecr }
    obtain ⟨places1, hupd, -⟩ := ok_of_spec (Slice.update_spec (lw.view s.owed) at1 o hat1_lt)
    refine ⟨_, o, (TcpEffect.owe_with_ts_effect mem s ends _ 0#u8 none ts_present ts_val ts_ecr _).mpr
      (.resetAck (r := (true, { s with owed := back places1, owed_len := len1 })) rfl
        (.queued hmut hroom hat0 (by unfold TcpEffect.wrapAt; exact hat1) hupd hlen1)),
      rfl, ⟨rfl, rfl, rfl⟩, finish_push o rfl ⟨rfl, rfl, rfl⟩ rfl places1 hupd, rfl, rfl, rfl, rfl⟩

private theorem send_of_owed_facts (o : Owed) :
    ∃ rq, send_of_owed o (owedLen o) = ok rq ∧
      (toAddrN rq.source) = localAddrOf o.ends.network ∧
      (toAddrN rq.destination) = remoteAddrOf o.ends.network ∧
      rq.protocol = 6#u8 ∧
      rq.payload.val = (owedLen o).val := by
  let p32 : U32 := if o.ts_present then 32#u32 else 20#u32
  have hp32_val : p32.val = (owedLen o).val := by
    cases hts : o.ts_present <;> simp [p32, owedLen, hts, fictionet_proto_tcp.segment.FIXED_LEN]
  have hlen : fictionet_interface_datagrams.length (owedLen o) = ok p32 := by
    unfold fictionet_interface_datagrams.length
    have h32 : (core.num.U32.MAX : U32).val = 4294967295 := by decide
    have hle40 : (owedLen o).val ≤ 40 := by
      cases hts : o.ts_present <;> simp [owedLen, hts, fictionet_proto_tcp.segment.FIXED_LEN]
    have hle : ¬ (owedLen o) > UScalar.cast .Usize core.num.U32.MAX := by
      intro hgt
      have h1 : (UScalar.cast .Usize core.num.U32.MAX).val < (owedLen o).val := hgt
      have h2 : (UScalar.cast .Usize core.num.U32.MAX).val = 4294967295 := by
        rw [UScalar.cast_val_eq, h32]
        rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
      omega
    simp only [lift, bind_ok, hle, ↓reduceIte, ok.injEq]
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq, hp32_val]
    exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
  cases hnet : o.ends.network with
  | V4 l r =>
    refine ⟨{ source := .V4 (core.num.U32.to_be_bytes l)
              destination := .V4 (core.num.U32.to_be_bytes r)
              protocol := PROTOCOL
              tos := o.tos
              hop_limit := o.hop_limit
              dont_fragment := true
              options := ()
              payload := p32
              receiver_limit := none
              initializing := false }, ?_, ?_, ?_, by simp [PROTOCOL_eq], hp32_val⟩
    · simp only [TcpEffect.send_of_owed_eq, TcpEffect.send_of_with_eq]
      simp only [hnet, TcpLayerHost.addresses_of_v4, hlen, bind_ok, uncurry]
    · simp [localAddrOf, AddressOctets.u32_from_to]
    · simp [remoteAddrOf, AddressOctets.u32_from_to]
  | V6 l r =>
    refine ⟨{ source := .V6 (core.num.U128.to_be_bytes l)
              destination := .V6 (core.num.U128.to_be_bytes r)
              protocol := PROTOCOL
              tos := o.tos
              hop_limit := o.hop_limit
              dont_fragment := true
              options := ()
              payload := p32
              receiver_limit := none
              initializing := false }, ?_, ?_, ?_, by simp [PROTOCOL_eq], hp32_val⟩
    · simp only [TcpEffect.send_of_owed_eq, TcpEffect.send_of_with_eq]
      simp only [hnet, TcpLayerHost.addresses_of_v6, hlen, bind_ok, uncurry]
    · simp [localAddrOf, AddressOctets.u128_from_to]
    · simp [remoteAddrOf, AddressOctets.u128_from_to]

/-! ### `HostForm` / `HostCalls` log invariants and `Kept` steppers -/

private def HostNoConnOk (hl : List (TcpProtoSpec.HostForm.HostEv Msg)) : Prop :=
  ∀ e ∈ hl,
    (match e with
      | .conn .. | .listen .. | .refused .. | .cookie .. | .cookieHeld .. => False
      | _ => True) ∧
    TcpProtoSpec.HostForm.EvOk (fun _ => []) [] e

private theorem names_nil_of_noConn {hl : List (TcpProtoSpec.HostForm.HostEv Msg)}
    (h : HostNoConnOk hl) : TcpProtoSpec.HostForm.names hl = [] := by
  induction hl with
  | nil => rfl
  | cons e rest ih =>
    have he := (h e List.mem_cons_self).1
    have hrest := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    cases e with
    | conn _ _ | cookie _ _ _ | cookieHeld _ _ => exact he.elim
    | closed _ _ _ | listen _ _ _ _ | ignored _ _ | discarded _ _ _ _ _ | refused _ _ _ _ =>
      exact hrest

private theorem hostNoConnOk_take {hl : List (TcpProtoSpec.HostForm.HostEv Msg)}
    (h : HostNoConnOk hl) (i : Nat) : HostNoConnOk (hl.take i) :=
  fun e he => h e (List.mem_of_mem_take he)

private theorem unmatchedIcmp_of_noConn {Secret : Type}
    {cfgOf : Secret → TcpProtoSpec.LocalConfig} {secret : Secret} {tolPpm : Nat}
    {cfg : TcpProtoSpec.EndpointConfig} {l : List (TcpProtoSpec.HostCalls.CallsEv Msg)}
    {cookies : Option TcpProtoSpec.Cookie.Tag}
    (closed : HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog l)) :
    TcpProtoSpec.HostCalls.UnmatchedIcmpOk cfgOf secret tolPpm cfg l cookies := by
  intro i _ _ _ _ pair _ cs _
  have closedPrefix : HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog (l.take i)) := by
    intro event member
    apply closed event
    rw [← List.take_append_drop i l, TcpProtoSpec.HostCalls.toHostLog_append]
    exact List.mem_append_left _ member
  simp [TcpProtoSpec.HostForm.held, names_nil_of_noConn closedPrefix]

private theorem hostThrottle_of_noConn {Secret : Type}
    {cfgOf : Secret → TcpProtoSpec.LocalConfig} {secret : Secret} {tolPpm : Nat}
    {cfg : TcpProtoSpec.EndpointConfig} {l : List (TcpProtoSpec.HostCalls.CallsEv Msg)}
    {cookies : Option TcpProtoSpec.Cookie.Tag}
    (closed : HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog l)) :
    TcpProtoSpec.HostCalls.HostChallengeThrottleOk cfgOf secret tolPpm cfg l cookies := by
  apply TcpProtoSpec.HostCalls.hostChallengeThrottleOk_of_none
  intro _ nm event _ _ member _
  exact (closed (.conn nm event) (List.mem_of_getElem? member)).1.elim

private theorem evOk_of_names_nil {pre : List (TcpProtoSpec.HostForm.HostEv Msg)}
    (hn : TcpProtoSpec.HostForm.names pre = []) {e : TcpProtoSpec.HostForm.HostEv Msg}
    (hne : match e with
      | .conn .. | .listen .. | .refused .. | .cookie .. | .cookieHeld .. => False
      | _ => True)
    (hok : TcpProtoSpec.HostForm.EvOk (fun _ => []) [] e) {dropSynFin : Bool} :
    TcpProtoSpec.HostForm.EvOk (fun _ => []) pre e dropSynFin := by
  have hheld : TcpProtoSpec.HostForm.held (fun _ => []) pre = ⟨[], []⟩ := by
    simp [TcpProtoSpec.HostForm.held, hn]
  cases e with
  | conn _ _ | listen _ _ _ _ | refused _ _ _ _ | cookie _ _ _ | cookieHeld _ _ => exact hne.elim
  | closed _ _ _ =>
    simp only [TcpProtoSpec.HostForm.EvOk, hheld]
    simpa [TcpProtoSpec.HostForm.EvOk, TcpProtoSpec.HostForm.held,
      TcpProtoSpec.HostForm.names] using hok
  | ignored _ _ =>
    simp only [TcpProtoSpec.HostForm.EvOk, hheld]
    simpa [TcpProtoSpec.HostForm.EvOk, TcpProtoSpec.HostForm.held,
      TcpProtoSpec.HostForm.names] using hok
  | discarded _ _ _ _ _ => exact hok

private theorem pairwise_toHostLog {l : List (TcpProtoSpec.HostCalls.CallsEv Msg)}
    (hnc : HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog l))
    (hnd : TcpProtoSpec.HostCalls.NonDecreasing l) :
    List.Pairwise (fun a b => ∀ ta tb, a.time = some ta → b.time = some tb → ta ≤ tb)
      (TcpProtoSpec.HostCalls.toHostLog l) := by
  induction l with
  | nil => exact .nil
  | cons e rest ih =>
    rw [TcpProtoSpec.HostCalls.NonDecreasing, List.pairwise_cons] at hnd
    have hmem_time : ∀ x ∈ TcpProtoSpec.HostCalls.toHostLog rest,
        HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog rest) →
        ∃ c ∈ rest, c.time = x.time := by
      intro x hx hncr
      clear ih hnd e hnc
      induction rest with
      | nil => cases hx
      | cons y ys ihy =>
        cases y with
        | host he =>
          simp only [TcpProtoSpec.HostCalls.toHostLog, List.mem_cons] at hx
          rcases hx with hx' | hx'
          · rw [hx']; exact ⟨.host he, List.mem_cons_self, rfl⟩
          · obtain ⟨c, hc, ht⟩ := ihy hx' (fun z hz => hncr z (List.mem_cons_of_mem _ hz))
            exact ⟨c, List.mem_cons_of_mem _ hc, ht⟩
        | closedOwe t a r bs =>
          simp only [TcpProtoSpec.HostCalls.toHostLog, List.mem_cons] at hx
          rcases hx with hx' | hx'
          · rw [hx']; exact ⟨.closedOwe t a r bs, List.mem_cons_self, rfl⟩
          · obtain ⟨c, hc, ht⟩ := ihy hx' (fun z hz => hncr z (List.mem_cons_of_mem _ hz))
            exact ⟨c, List.mem_cons_of_mem _ hc, ht⟩
        | listenOwe t nm a r bs =>
          simp only [TcpProtoSpec.HostCalls.toHostLog, List.mem_cons] at hx
          rcases hx with hx' | hx'
          · rw [hx']; exact ⟨.listenOwe t nm a r bs, List.mem_cons_self, rfl⟩
          · obtain ⟨c, hc, ht⟩ := ihy hx' (fun z hz => hncr z (List.mem_cons_of_mem _ hz))
            exact ⟨c, List.mem_cons_of_mem _ hc, ht⟩
        | connRstOwe _ _ _ _ _ _ _ | abortOwe _ _ _ _ _ | keepAliveAbortOwe _ _ _ _ _
        | queueReport _ _ _ | negativeAdvice _ _ _ | unsentSeg _ _ _ _ _ | release _ _ _
        | cookieOwe _ _ _ _ =>
          exact (hncr _ List.mem_cons_self).1.elim
        | sendReply _ _ _ _ | unsentReply _ _ _ _ _
        | sendConnReply _ _ _ _ _ | unsentConnReply _ _ _ _ _ _
        | flushAbort _ _ | deferred _ _ | pullReport _ _ _ | droppedReply _
        | unmatchedIcmp _ _ | unmatchedPath _ _ _ _ _
        | hostRefused _ _ _ | localSetting _ _ | clockTick _ | upperRefusal _ =>
          obtain ⟨c, hc, ht⟩ := ihy hx hncr
          exact ⟨c, List.mem_cons_of_mem _ hc, ht⟩
    cases e with
    | host he =>
      have hncr : HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog rest) :=
        fun z hz => hnc z (List.mem_cons_of_mem _ hz)
      refine List.Pairwise.cons (fun b hb ta tb hta htb => ?_) (ih hncr hnd.2)
      obtain ⟨c, hc, hct⟩ := hmem_time b hb hncr
      exact hnd.1 c hc ta tb hta (hct.trans htb)
    | closedOwe t a r bs =>
      have hncr : HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog rest) :=
        fun z hz => hnc z (List.mem_cons_of_mem _ hz)
      refine List.Pairwise.cons (fun b hb ta tb hta htb => ?_) (ih hncr hnd.2)
      obtain ⟨c, hc, hct⟩ := hmem_time b hb hncr
      exact hnd.1 c hc ta tb hta (hct.trans htb)
    | listenOwe t nm a r bs =>
      have hncr : HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog rest) :=
        fun z hz => hnc z (List.mem_cons_of_mem _ hz)
      refine List.Pairwise.cons (fun b hb ta tb hta htb => ?_) (ih hncr hnd.2)
      obtain ⟨c, hc, hct⟩ := hmem_time b hb hncr
      exact hnd.1 c hc ta tb hta (hct.trans htb)
    | connRstOwe _ _ _ _ _ _ _ | abortOwe _ _ _ _ _ | keepAliveAbortOwe _ _ _ _ _
    | queueReport _ _ _ | negativeAdvice _ _ _ | unsentSeg _ _ _ _ _ | release _ _ _
    | cookieOwe _ _ _ _ =>
      exact (hnc _ List.mem_cons_self).1.elim
    | sendReply _ _ _ _ | unsentReply _ _ _ _ _
    | sendConnReply _ _ _ _ _ | unsentConnReply _ _ _ _ _ _
    | flushAbort _ _ | deferred _ _ | pullReport _ _ _ | droppedReply _
    | unmatchedIcmp _ _ | unmatchedPath _ _ _ _ _
    | hostRefused _ _ _ | localSetting _ _ | clockTick _ | upperRefusal _ =>
      exact ih hnc hnd.2

private theorem hostFinished_of_noConn {Secret : Type}
    (cfgOf : Secret → TcpProtoSpec.LocalConfig) (secret : Secret) (tolPpm : Nat)
    (cfg : TcpProtoSpec.EndpointConfig)
    {l : List (TcpProtoSpec.HostCalls.CallsEv Msg)}
    (hnc : HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog l))
    (hnd : TcpProtoSpec.HostCalls.NonDecreasing l) :
    (TcpProtoSpec.HostForm.form Msg cfgOf secret tolPpm cfg).Finished
      (TcpProtoSpec.HostCalls.toHostLog l) := by
  have hnames := names_nil_of_noConn hnc
  refine ⟨fun _ => [], ⟨(fun nm hm => by rw [hnames] at hm; cases hm), ?_⟩,
    ⟨(fun nm hm => by rw [hnames] at hm; cases hm),
     (fun nm hm => by rw [hnames] at hm; cases hm)⟩⟩
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_, pairwise_toHostLog hnc hnd, ?_⟩
  · intro i e hi
    have hmem : e ∈ TcpProtoSpec.HostCalls.toHostLog l := List.mem_of_getElem? hi
    obtain ⟨hne, hok⟩ := hnc e hmem
    exact evOk_of_names_nil (names_nil_of_noConn (hostNoConnOk_take hnc i)) hne hok
  · intro i nm x hi
    have hmem : TcpProtoSpec.HostForm.HostEv.conn nm x ∈ TcpProtoSpec.HostCalls.toHostLog l :=
      List.mem_of_getElem? hi
    exact (hnc _ hmem).1.elim
  · intro i t lw la hi
    have hmem : TcpProtoSpec.HostForm.HostEv.refused t lw la .portInUse ∈ TcpProtoSpec.HostCalls.toHostLog l :=
      List.mem_of_getElem? hi
    exact (hnc _ hmem).1.elim
  · intro i nm₁ nm₂ p _ hp
    simp [TcpProtoSpec.HostForm.recordAt, TcpProtoSpec.HostForm.stateOf,
      TcpProtoSpec.HostForm.current] at hp
  · intro i nm x _ _ _ _ _ hi
    have hmem : TcpProtoSpec.HostForm.HostEv.conn nm x ∈ TcpProtoSpec.HostCalls.toHostLog l :=
      List.mem_of_getElem? hi
    exact (hnc _ hmem).1.elim
  · intro nm hm
    rw [hnames] at hm; cases hm
  · refine ⟨fun i nm x _ found => (hnc _ (List.mem_of_getElem? found)).1.elim, ?_⟩
    unfold TcpProtoSpec.HostForm.CookieOpensOk
    exact ⟨fun i nm x _ _ found => (hnc _ (List.mem_of_getElem? found)).1.elim,
      fun i nm x _ found => (hnc _ (List.mem_of_getElem? found)).1.elim⟩

/-! ## The top theorem -/

/-- The translated TCP layer (`FictionetLayerTcp`) meets `rfc/tcp`
(`TcpProtoSpec.HostCalls.form`) in the call form (`Machines.Calls.MeetsRfc`)
from any valid initial state `s₀` with empty owed-reset queue and closed rows,
whose clock is below the ceiling `FAR - 1` (`Tcp::new` starts it at `0`). -/
theorem tcp_meets_rfc {Secret : Type}
    (mem : memory.Memory M Bf Rn Rw Ow)
    (cfgOf : Secret → TcpProtoSpec.LocalConfig) (secret : Secret) (tolPpm : Nat)
    (cfg : TcpProtoSpec.EndpointConfig)
    (s₀ : Tcp M Bf Rn Rw Ow) (n : Usize)
    (hOwed : lawfulOwedN mem)
    (hRows : rowsOkN mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (hlen : s₀.owed_len = 0#usize)
    (hcap : ∀ places, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s₀.owed = ok places →
      s₀.owed_start.val < places.length ∧ places.length + places.length ≤ Usize.max)
    (hrep : s₀.reports_owed = false)
    (hdef : s₀.deferred_mask = 0#u8)
    (hclock : s₀.clock.val < seq.FAR.val - 1)
    (hn : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s₀.rows = ok n)
    (hclosed : ∀ i row, i.val < n.val →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s₀.rows i = ok (some row) →
      row.incarnation.state = .Closed ∧ row.owes = false ∧ row.incarnation.timers.wake = seq.FAR) :
    ∃ Rel,
      Rel s₀ [] [] ∧
      MeetsRfc
        (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple
          mem)
        (Api.none (Tcp M Bf Rn Rw Ow))
        (TcpProtoSpec.HostCalls.form fictionet_interface_datagrams.IcmpMessage cfgOf secret tolPpm cfg)
        tcpReadingN
        TcpProtoSpec.maxIpPayload
        tcpBackN
        (fun _ _ => False)
        Rel := by
  obtain ⟨view, has_ref, has_mut⟩ := hOwed
  let lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst := ⟨view, has_ref, has_mut⟩
  have hRows' : RowsLaw mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst := hRows
  let cap : Nat := (lw.view s₀.owed).length
  obtain ⟨hstart₀, hcap_add⟩ := hcap (lw.view s₀.owed) (lw.as_ref s₀.owed)
  have hcap_pos : 0 < cap := by omega
  let rfc := TcpProtoSpec.HostCalls.form Msg cfgOf secret tolPpm cfg
  let rd : Reading (TcpProtoSpec.HostCalls.CallsBelow Msg) TcpProtoSpec.HostForm.Up
      TcpProtoSpec.HostForm.Above TcpProtoSpec.HostForm.Down
      (Took Bl Nr) (Told Ab Empty Nr) (Asked fictionet_core.layer.NoUnit Ur Empty) (Item Rd Rf) :=
    tcpReadingN
  let Rel : Tcp M Bf Rn Rw Ow → List (TcpProtoSpec.HostCalls.CallsEv Msg) →
      List (Calls.Ev Bl Ab fictionet_core.layer.NoUnit Ur Rd Rf Empty Empty Nr) → Prop :=
    fun s l h =>
      ∃ q,
        ClosedRows mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst n s.rows ∧
        s.reports_owed = false ∧
        (s.deferred_mask = 0#u8 ∨ (s.deferred_mask = DEFERRED_OWED ∧ 0 < s.owed_len.val)) ∧
        QueueMatch lw cap s q ∧
        TcpProtoSpec.HostCalls.owedState l = some { replies := q, aborts := [] } ∧
        TcpProtoSpec.HostCalls.pendingReports l = some [] ∧
        TcpProtoSpec.HostCalls.NonDecreasing l ∧
        HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog l) ∧
        (s.clock.val ≤ max (rfc.latest l) s₀.clock.val ∧ rfc.latest l < seq.FAR.val) ∧
        Kept rfc rd l h
  have recov : ∀ {l q}, HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog l) →
      TcpProtoSpec.HostCalls.owedState l = some { replies := q, aborts := [] } →
      TcpProtoSpec.HostCalls.pendingReports l = some [] →
      TcpProtoSpec.HostCalls.NonDecreasing l →
      ∀ t, rfc.Recoverable l t := fun hnc hq hprs hnd t =>
    TcpProtoSpec.HostCalls.recoverable_of_hostFinished
      (hostFinished_of_noConn cfgOf secret tolPpm cfg hnc hnd) hq hprs hnd
      (unmatchedIcmp_of_noConn hnc) (hostThrottle_of_noConn hnc) t
  have allowedOf : ∀ {l q}, HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog l) →
      TcpProtoSpec.HostCalls.owedState l = some { replies := q, aborts := [] } →
      TcpProtoSpec.HostCalls.pendingReports l = some [] →
      TcpProtoSpec.HostCalls.NonDecreasing l →
      rfc.Allowed l := fun hnc hq hprs hnd =>
    ⟨TcpProtoSpec.HostForm.form_finished_allowed
        (hostFinished_of_noConn cfgOf secret tolPpm cfg hnc hnd),
      ⟨_, hq⟩, ⟨_, hprs⟩, hnd, unmatchedIcmp_of_noConn hnc, hostThrottle_of_noConn hnc⟩
  -- A call that steps the clock logs an event at the call's clock, which keeps the clock in the log.
  have clkStep : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (TcpProtoSpec.HostCalls.CallsEv Msg)}
      {e : TcpProtoSpec.HostCalls.CallsEv Msg} (now : U64) (s' : Tcp M Bf Rn Rw Ow),
      (s.clock.val ≤ max (rfc.latest l) s₀.clock.val ∧ rfc.latest l < seq.FAR.val) →
      s'.clock = TcpLayerStepClock.effNow s now →
      rfc.time e = some (rfc.clock l now) →
      s'.clock.val ≤ max (rfc.latest (l ++ [e])) s₀.clock.val ∧
        rfc.latest (l ++ [e]) < seq.FAR.val := fun now s' h hs' he => by
    rw [hs']
    exact TcpLayerTopClock.clock_step rfc h (Nat.le_of_eq (TcpLayerStepClock.effNow_val _ now)) he
  -- The clock tick such a call logs when it has nothing else to log.
  have tickOf : ∀ {l : List (TcpProtoSpec.HostCalls.CallsEv Msg)} {q} (t : Nat),
      rfc.latest l ≤ t →
      HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog l) →
      TcpProtoSpec.HostCalls.owedState l = some { replies := q, aborts := [] } →
      TcpProtoSpec.HostCalls.pendingReports l = some [] →
      TcpProtoSpec.HostCalls.NonDecreasing l →
      TcpProtoSpec.HostCalls.owedState (l ++ [.clockTick t]) = some { replies := q, aborts := [] } ∧
      TcpProtoSpec.HostCalls.pendingReports (l ++ [.clockTick t]) = some [] ∧
      TcpProtoSpec.HostCalls.NonDecreasing (l ++ [.clockTick t]) ∧
      HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog (l ++ [.clockTick t])) :=
    fun t hle hnc hoq hprs hnd => by
      refine ⟨?_, ?_, nonDecreasing_snoc cfgOf secret tolPpm cfg hnd rfl hle, ?_⟩
      · unfold TcpProtoSpec.HostCalls.owedState at hoq ⊢
        rw [TcpProtoSpec.HostCalls.owedFrom_append, hoq]; rfl
      · unfold TcpProtoSpec.HostCalls.pendingReports at hprs ⊢
        rw [TcpProtoSpec.HostCalls.pendingReportsFrom_append, hprs]; rfl
      · rw [TcpProtoSpec.HostCalls.toHostLog_append]
        simpa [TcpProtoSpec.HostCalls.toHostLog] using hnc
  have hclk_qm : ∀ (s : Tcp M Bf Rn Rw Ow) (q : List TcpProtoSpec.HostCalls.QueuedReply) (now : U64),
      QueueMatch lw cap s q →
      QueueMatch lw cap (if TcpLayerStepClock.clockAt now > s.clock then { s with clock := TcpLayerStepClock.clockAt now } else s) q := fun s q now hqm => by
    by_cases hgt : TcpLayerStepClock.clockAt now > s.clock
    · simp only [hgt, ↓reduceIte]
      exact
        (hqm.frame rfl rfl rfl)
    · simp only [hgt, ↓reduceIte]
      exact hqm
  refine ⟨Rel, ?_, ?_⟩
  · -- Initial state
    refine ⟨[], ⟨hn, hclosed⟩, hrep, Or.inl hdef,
      { cap_eq := rfl, cap_pos := hcap_pos, cap_add := hcap_add, start_lt := hstart₀,
        len_le := by rw [hlen]; simp, q_len := by rw [hlen]; simp,
        entry := fun _ hk => by simp at hk, syn_mss := fun _ hk => by simp at hk },
      rfl, rfl, .nil, (fun _ hm => by cases hm),
      ⟨Nat.le_max_right _ _, TcpLayerTopClock.latest_nil_lt_far rfc⟩,
      ⟨TcpProtoSpec.HostCalls.form_allowed_nil, rfl, rfl, .nil, .nil⟩⟩
  · refine
      { kept := fun ⟨_, _, _, _, _, _, _, _, _, _, hk⟩ => hk
        arrive := fun {s l h} now b hrel =>
          (fun hf => by
            obtain ⟨a, s', ha, hh, hdisj⟩ := hf now b hrel
            rcases hdisj with ⟨es, hr, hat, hon, hhe, hrf⟩ | h2
            · exact ⟨a, s', ha, hh, Or.inl ⟨es, fun _ => hr, hat, hon, hhe, hrf⟩⟩
            · obtain ⟨hdone, howes, hctl, hrest⟩ := h2
              exact ⟨a, s', ha, hh, Or.inr ⟨hdone, howes, hctl, hrest⟩⟩)
          (?_ : ∀ {s l h} (now : U64)
            (b : fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
              (fictionet_interface_datagrams.Errored (Slice U8))), Rel s l h →
            ∃ a s',
              (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple mem).arrive s now b = ok (a, s') ∧
              Hands (fun pu b => ∃ proto, b = fictionet_interface_datagrams.Up.Upward
                (fictionet_interface_datagrams.Upward.Transport proto pu.datagram)) b a ∧
              ((∃ es, Rel s' (l ++ es) (h ++ .below b :: answer a) ∧
                rfc.At (rfc.clock l now) es ∧ OnTime rfc l es (rfc.clock l now) (rfc.clock l now) ∧
                (a = .Held → HeldThen (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple mem) rfc (fun _ _ => False) Rel s' (l ++ es) (h ++ [.below b]) now) ∧
                ∀ x, a = .Up x → ∀ why, (fun _ _ => False) why x → ∃ s'' es',
                  (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple mem).refused s' now why = ok s'' ∧
                  Rel s'' (l ++ es ++ es') (h ++ .below b :: answer a ++ [.above (.refusal why)]) ∧
                  rfc.At (rfc.clock (l ++ es) now) es' ∧
                  OnTime rfc (l ++ es) es' (rfc.clock (l ++ es) now) (rfc.clock (l ++ es) now)) ∨
               (a = .Done ∧ (OwesPrepare (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple mem) s now ∨
                  HeldBack (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple mem) s now) ∧
                rfc.controlOnly l (rd.below (downs h) (.record b)) ∧
                ∃ es, Rel s' (l ++ es) (h ++ [.offered b]) ∧
                rfc.At (rfc.clock l now) es ∧ OnTime rfc l es (rfc.clock l now) (rfc.clock l now))))
        call := fun _ q _ _ => q.elim
        pull := ?_
        header := fun rq _ => nomatch rq
        want := fun _ rq _ => nomatch rq
        prepare := ?_
        unblocked := ?_
        wake := ?_
        progress := ?_ }
    · -- arrive
      intro s l h now b ⟨q, hcl, hrep_s, hdef_s, hqm, hoq, hprs, hnd, hnc, hclk, hk⟩
      let t : Nat := rfc.clock l now
      have ht_ge : rfc.latest l ≤ t := Nat.le_max_right _ _
      let sClk : Tcp M Bf Rn Rw Ow := if TcpLayerStepClock.clockAt now > s.clock then { s with clock := TcpLayerStepClock.clockAt now } else s
      have hsc : Tcp.step_clock mem s now = ok (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock, sClk) := by
        rw [TcpLayerStepClock.step_clock_ite]; by_cases hgt : TcpLayerStepClock.clockAt now > s.clock <;> simp [sClk, hgt]
      have hsClk_rows : sClk.rows = s.rows := by dsimp [sClk]; split <;> rfl
      have hsClk_rep : sClk.reports_owed = s.reports_owed := by dsimp [sClk]; split <;> rfl
      have hsClk_dm : sClk.deferred_mask = s.deferred_mask := by dsimp [sClk]; split <;> rfl
      have hsClk_owed : sClk.owed = s.owed := by dsimp [sClk]; split <;> rfl
      have hsClk_len : sClk.owed_len = s.owed_len := by dsimp [sClk]; split <;> rfl
      have hcl_clk : ClosedRows mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst n sClk.rows :=
        hsClk_rows ▸ hcl
      have hqm_clk : QueueMatch lw cap sClk q := hclk_qm s q now hqm
      have hdef_clk : sClk.deferred_mask = 0#u8 ∨ (sClk.deferred_mask = DEFERRED_OWED ∧ 0 < sClk.owed_len.val) := by
        rw [hsClk_dm, hsClk_len]; exact hdef_s
      have hclkA : ∀ e : TcpProtoSpec.HostCalls.CallsEv Msg, rfc.time e = some t →
          sClk.clock.val ≤ max (rfc.latest (l ++ [e])) s₀.clock.val ∧
            rfc.latest (l ++ [e]) < seq.FAR.val :=
        fun e he => clkStep now sClk hclk (TcpLayerStepClock.stepped_clock s now) he
      cases b with
      | ProbeDue p pn =>
        have harr : Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive
            mem s now (.ProbeDue p pn) = ok (.Done, sClk) := by
          simp only [TcpEffect.Tcp.takes_arrive_eq]
          rw [hsc, bind_ok]; simp only [uncurry_apply_pair]
        let ev : TcpProtoSpec.HostCalls.CallsEv Msg :=
          .unmatchedPath t (toAddrN pn.source) (toAddrN pn.destination) pn.tos.val pn.mtu.val
        have hnd' : TcpProtoSpec.HostCalls.NonDecreasing (l ++ [ev]) :=
          nonDecreasing_snoc cfgOf secret tolPpm cfg hnd rfl ht_ge
        have hoq' : TcpProtoSpec.HostCalls.owedState (l ++ [ev]) = some { replies := q, aborts := [] } := by
          unfold TcpProtoSpec.HostCalls.owedState at hoq ⊢
          rw [TcpProtoSpec.HostCalls.owedFrom_append, hoq]; rfl
        have hprs' : TcpProtoSpec.HostCalls.pendingReports (l ++ [ev]) = some [] := by
          unfold TcpProtoSpec.HostCalls.pendingReports at hprs ⊢
          rw [TcpProtoSpec.HostCalls.pendingReportsFrom_append, hprs]; rfl
        have hnc' : HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog (l ++ [ev])) := by
          rw [TcpProtoSpec.HostCalls.toHostLog_append]
          simpa [ev, TcpProtoSpec.HostCalls.toHostLog] using hnc
        have hk' : Kept rfc rd (l ++ [ev]) (h ++ .below (.ProbeDue p pn) :: answer .Done) :=
          kept_step cfgOf secret tolPpm cfg hk (allowedOf hnc' hoq' hprs' hnd')
            (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.below, tookBelow, rd, answer])
            (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.above, tookAbove, answer])
            (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.up, ups, answer])
            (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.down, downs, answer])
        exact ⟨.Done, sClk, harr, trivial, Or.inl ⟨[ev],
          ⟨q, hcl_clk, hsClk_rep.trans hrep_s, hdef_clk, hqm_clk, hoq', hprs', hnd', hnc', hclkA ev rfl, hk'⟩,
          (fun e he t' ht' => by rw [List.mem_singleton] at he; subst he; cases ht'; rfl),
          (fun _ => recov hnc' hoq' hprs' hnd' _), (fun h => by cases h), (fun _ h => by cases h)⟩⟩
      | Upward u =>
        cases u with
        | Error proto e =>
          have hrep_e := report_closed hRows' sClk n hcl_clk e
          let sClk' : Tcp M Bf Rn Rw Ow := { sClk with too_big := none }
          have harr : Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive
              mem s now (.Upward (.Error proto e)) = ok (.Done, sClk') := by
            simp only [TcpEffect.Tcp.takes_arrive_eq]
            rw [hsc, bind_ok]; simp only [uncurry_apply_pair, hrep_e, bind_ok, sClk']
          let ev : TcpProtoSpec.HostCalls.CallsEv Msg := .unmatchedIcmp t (erroredN e)
          have hnd' : TcpProtoSpec.HostCalls.NonDecreasing (l ++ [ev]) :=
            nonDecreasing_snoc cfgOf secret tolPpm cfg hnd rfl ht_ge
          have hoq' : TcpProtoSpec.HostCalls.owedState (l ++ [ev]) = some { replies := q, aborts := [] } := by
            unfold TcpProtoSpec.HostCalls.owedState at hoq ⊢
            rw [TcpProtoSpec.HostCalls.owedFrom_append, hoq]; rfl
          have hprs' : TcpProtoSpec.HostCalls.pendingReports (l ++ [ev]) = some [] := by
            unfold TcpProtoSpec.HostCalls.pendingReports at hprs ⊢
            rw [TcpProtoSpec.HostCalls.pendingReportsFrom_append, hprs]; rfl
          have hnc' : HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog (l ++ [ev])) := by
            rw [TcpProtoSpec.HostCalls.toHostLog_append]
            simpa [ev, TcpProtoSpec.HostCalls.toHostLog] using hnc
          have hk' : Kept rfc rd (l ++ [ev]) (h ++ .below (.Upward (.Error proto e)) :: answer .Done) :=
            kept_step cfgOf secret tolPpm cfg hk (allowedOf hnc' hoq' hprs' hnd')
              (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.below, tookBelow, rd, answer])
              (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.above, tookAbove, answer])
              (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.up, ups, answer])
              (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.down, downs, answer])
          exact ⟨.Done, sClk', harr, trivial, Or.inl ⟨[ev],
            ⟨q, hcl_clk, hsClk_rep.trans hrep_s, hdef_clk,
              (by cases hqm_clk; constructor <;> assumption), hoq', hprs', hnd', hnc', hclkA ev rfl, hk'⟩,
            (fun e' he' t' ht' => by rw [List.mem_singleton] at he'; subst he'; cases ht'; rfl),
            (fun _ => recov hnc' hoq' hprs' hnd' _), (fun h => by cases h), (fun _ h => by cases h)⟩⟩
        | Transport proto dg =>
          obtain ⟨srcA, dstA, net, haddr, hnet_of, hsrc_eq, hdst_eq, hfam⟩ := dg_addresses_ok dg
          obtain ⟨bytes, hbytes, hbytes_val⟩ := dg_datagram_ok dg
          let syns : Syns := if (dg.directed_broadcast || (match dg.link with
              | .Unicast => false | _ => true)) || (dg.source_directed_broadcast || dg.source_anycast)
            then Syns.Ignored else Syns.Taken
          have hsyns : syns_of dg = ok syns := TcpLayerHost.syns_of_eq dg
          obtain ⟨ce, hce⟩ := ce_of_ok net dg
          let groupDest := dg.directed_broadcast ||
            (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup
          have discardGroup (group : groupDest = true) :
              (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple mem).arrive
                s now (.Upward (.Transport proto dg)) = ok (.Done, sClk) := by
            apply TcpLayerHost.arrive_discard_group mem s now proto dg srcA dstA net haddr hnet_of
            cases net <;> exact group
          have htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
              groupDest = false →
              Tcp.take_with_ce mem s net bytes syns ce now = ok (r, s') →
              Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive
                mem s now (.Upward (.Transport proto dg)) = ok (.Done, s') := by
            intro r s' unicast ht
            apply TcpLayerHost.arrive_take_unicast mem s now proto dg srcA dstA net bytes syns ce r s'
              haddr hnet_of (by cases net <;> exact unicast) hbytes hsyns hce
            cases ce <;> simpa [TcpLayerTakeWithCe.take_with_ce_eq] using ht
          have htwc := take_with_ce_falls_to_general hRows' s n hcl net bytes syns ce now
          have hsrc_dst_net :
              (match toAddrN srcA, toAddrN dstA with
                | .v4 s, .v4 d => TcpProtoSpec.Network.ipv4 d s
                | .v6 s, .v6 d => TcpProtoSpec.Network.ipv6 d s
                | _, _ => TcpProtoSpec.Network.ipv4 0#32 0#32) = netSwap (netOf net) := by
            rcases hfam with ⟨a, b, rfl, rfl, rfl⟩ | ⟨a, b, rfl, rfl, rfl⟩ <;> rfl
          have hnet_pair : ∀ (sp dp : UInt16),
              TcpProtoSpec.HostForm.network ⟨⟨toAddrN dstA, dp⟩, ⟨toAddrN srcA, sp⟩⟩ =
                some (netSwap (netOf net)) := by
            intro sp dp
            rcases hfam with ⟨a, b, rfl, rfl, rfl⟩ | ⟨a, b, rfl, rfl, rfl⟩ <;>
              simp [TcpProtoSpec.HostForm.network, netSwap, netOf]
          have hbelow_eq :
              rd.below (downs h) (.record (.Upward (.Transport proto dg))) =
                TcpProtoSpec.HostCalls.CallsBelow.host
                  (TcpProtoSpec.HostForm.Below.segment (toAddrN srcA) (toAddrN dstA)
                    { bytes := octsN bytes.val
                      facts :=
                        { segment := ()
                          broadcastDestination :=
                            dg.directed_broadcast ||
                            (match dg.link with | .Unicast => false | _ => true) ||
                            (netSwap (netOf net)).localGroup
                          sourceValid :=
                            !dg.source_directed_broadcast &&
                            !dg.source_anycast &&
                            !(netSwap (netOf net)).remoteGroup
                          sourceUnspecified := TcpProtoSpec.unspecifiedSource (toAddrN srcA)
                          more := false
                          ce :=
                            if dg.packet.val.length < 2 then false
                            else if (dg.packet.val.getD 0 0#u8).val / 16 = 6 then
                              (((dg.packet.val.getD 0 0#u8).val % 16 * 16 +
                                (dg.packet.val.getD 1 0#u8).val / 16) % 4) == 3
                            else ((dg.packet.val.getD 1 0#u8).val % 4) == 3
                          returnRoute := none }
                      ip := { localAddress := toAddrN dstA, ipOptions := [] } }) := by
            dsimp only [rd]
            simp only [← hsrc_eq, ← hdst_eq, hsrc_dst_net, hbytes_val]
            by_cases hc : dg.start.val ≤ dg.end.val ∧ dg.end.val ≤ dg.packet.val.length <;> simp [hc]
          let segIn : TcpProtoSpec.SegmentIn :=
            { bytes := octsN bytes.val
              facts :=
                { segment := ()
                  broadcastDestination :=
                    dg.directed_broadcast ||
                    (match dg.link with | .Unicast => false | _ => true) ||
                    (netSwap (netOf net)).localGroup
                  sourceValid :=
                    !dg.source_directed_broadcast &&
                    !dg.source_anycast &&
                    !(netSwap (netOf net)).remoteGroup
                  sourceUnspecified := TcpProtoSpec.unspecifiedSource (toAddrN srcA)
                  more := false
                  ce :=
                    if dg.packet.val.length < 2 then false
                    else if (dg.packet.val.getD 0 0#u8).val / 16 = 6 then
                      (((dg.packet.val.getD 0 0#u8).val % 16 * 16 +
                        (dg.packet.val.getD 1 0#u8).val / 16) % 4) == 3
                    else ((dg.packet.val.getD 1 0#u8).val % 4) == 3
                  returnRoute := none }
              ip := { localAddress := toAddrN dstA, ipOptions := [] } }
          obtain ⟨decR, hdec, hdec_post⟩ := TcpLayerCalls.decode_received_total_rfc net bytes
          cases decR with
          | Err decErr =>
            have htg : Tcp.take_general mem s net bytes syns ce now = ok (.Dropped, sClk) :=
              TcpLayerTakeGeneral.of_run mem (.dropped hsc hdec)
            have harr : (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple mem).arrive
                s now (.Upward (.Transport proto dg)) = ok (.Done, sClk) := by
              cases group : groupDest
              · exact htake_arr .Dropped sClk group (htwc.trans htg)
              · exact discardGroup group
            obtain ⟨errSpec, hrec_raw⟩ := hdec_post
            have hrec_raw' : TcpProtoSpec.Received (netOf net) (octsN bytes.val) (.drop errSpec) := by
              cases net <;> exact hrec_raw
            have hrec := received_swap (netOf net) (octsN bytes.val) (.drop errSpec) hrec_raw'
            let ev : TcpProtoSpec.HostCalls.CallsEv Msg :=
              .host (.discarded t (toAddrN srcA) (toAddrN dstA) segIn errSpec)
            have hnd' : TcpProtoSpec.HostCalls.NonDecreasing (l ++ [ev]) :=
              nonDecreasing_snoc cfgOf secret tolPpm cfg hnd rfl ht_ge
            have hoq' : TcpProtoSpec.HostCalls.owedState (l ++ [ev]) = some { replies := q, aborts := [] } := by
              unfold TcpProtoSpec.HostCalls.owedState at hoq ⊢
              rw [TcpProtoSpec.HostCalls.owedFrom_append, hoq]; rfl
            have hprs' : TcpProtoSpec.HostCalls.pendingReports (l ++ [ev]) = some [] := by
              unfold TcpProtoSpec.HostCalls.pendingReports at hprs ⊢
              rw [TcpProtoSpec.HostCalls.pendingReportsFrom_append, hprs]; rfl
            have hnc' : HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog (l ++ [ev])) := by
              rw [TcpProtoSpec.HostCalls.toHostLog_append]
              intro x hx
              rcases List.mem_append.mp hx with hx | hx
              · exact hnc x hx
              · simp only [ev, TcpProtoSpec.HostCalls.toHostLog, List.mem_singleton] at hx
                subst hx
                exact ⟨trivial, rfl, netSwap (netOf net), hnet_pair _ _, hrec⟩
            have hk' : Kept rfc rd (l ++ [ev]) (h ++ .below (.Upward (.Transport proto dg)) :: answer .Done) :=
              kept_step cfgOf secret tolPpm cfg hk (allowedOf hnc' hoq' hprs' hnd')
                (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.below, TcpProtoSpec.HostForm.HostEv.below,
                      TcpProtoSpec.HostCalls.hostBelowToCalls, tookBelow, answer, hbelow_eq, segIn])
                (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.above, TcpProtoSpec.HostForm.HostEv.above,
                      tookAbove, answer])
                (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.up, TcpProtoSpec.HostForm.HostEv.up,
                      ups, answer])
                (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.down, TcpProtoSpec.HostForm.HostEv.down,
                      downs, answer])
            exact ⟨.Done, sClk, harr, trivial, Or.inl ⟨[ev],
              ⟨q, hcl_clk, hsClk_rep.trans hrep_s, hdef_clk, hqm_clk, hoq', hprs', hnd', hnc', hclkA ev rfl, hk'⟩,
              (fun e' he' t' ht' => by rw [List.mem_singleton] at he'; subst he'; cases ht'; rfl),
              (fun _ => recov hnc' hoq' hprs' hnd' _), (fun h => by cases h), (fun _ h => by cases h)⟩⟩
          | Ok decoded =>
            obtain ⟨seg, hrec_raw, hseg_hdr, hseg_data⟩ := hdec_post
            have hrec_raw' : TcpProtoSpec.Received (netOf net) (octsN bytes.val) (.accept seg) := by
              cases net <;> exact hrec_raw
            have hrec := received_swap (netOf net) (octsN bytes.val) (.accept seg) hrec_raw'
            have h4do : 4 * decoded.fields.data_offset.val ≤ bytes.length := by
              have h1 := hrec_raw'.2.2.2.1
              rw [← hrec_raw'.2.2.2.2.2.1, hseg_hdr] at h1
              simpa [Slice.length] using h1
            obtain ⟨sg, hsg, -⟩ := TcpEffect.seg_of_exists decoded (Slice.len bytes)
              (by rw [Slice.len_val]; exact h4do)
            obtain ⟨gseq, gack, gfl, -, -, gtext, -, -⟩ :=
              TcpLayerArrive.seg_of_facts decoded (Slice.len bytes) sg hsg
            have hseg_seq : seg.header.seq = UInt32.ofNat sg.seq.val := by rw [hseg_hdr, gseq]
            have hseg_ack : seg.header.ack = UInt32.ofNat sg.ack.val := by rw [hseg_hdr, gack]
            have hseg_flags : seg.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val := by rw [hseg_hdr, gfl]
            have hseg_text : sg.text.val = seg.data.length := by
              rw [gtext, Slice.len_val, hseg_data, List.length_map, List.length_drop]
            have htext_lt : sg.text.val < 4294967296 := by
              have hmx := hrec_raw'.2.1
              have hle : TcpProtoSpec.maxSegmentLen (netOf net) ≤ TcpProtoSpec.maxIpPayload := by
                cases net <;> simp [netOf, TcpProtoSpec.maxSegmentLen, TcpProtoSpec.maxIpPayload]
              unfold TcpProtoSpec.maxIpPayload at hle
              have hlen_tb : (octsN bytes.val).length = bytes.val.length := List.length_map ..
              rw [hlen_tb] at hmx
              rw [hseg_text, hseg_data, List.length_map, List.length_drop]
              omega
            let arr : TcpProtoSpec.HostForm.Arriving :=
              { source := toAddrN srcA, destination := toAddrN dstA, s := segIn, seg := seg }
            have hacc : arr.Accepted := ⟨netSwap (netOf net), hnet_pair _ _, hrec⟩
            obtain ⟨syns', hsyns', hign⟩ := TcpLayerHost.syn_ignored_rfc dg net sg.flags seg hseg_flags
            rw [hsyns] at hsyns'; obtain rfl := ok_inj hsyns'
            have hign' : syn_ignored sg.flags syns net = ok (TcpProtoSpec.discardsSyn arr.arrival) := by
              rcases hfam with ⟨a, b, rfl, rfl, rfl⟩ | ⟨a, b, rfl, rfl, rfl⟩ <;> exact hign
            have groupEq : TcpProtoSpec.discardsBroadcast arr.arrival = groupDest := rfl
            cases ingress : TcpProtoSpec.Lookup.discardsIngress arr.arrival with
            | true =>
              have harr : (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple mem).arrive
                  s now (.Upward (.Transport proto dg)) = ok (.Done, sClk) := by
                cases group : groupDest
                · have hdisc : TcpProtoSpec.discardsSyn arr.arrival = true := by
                    simpa [TcpProtoSpec.Lookup.discardsIngress, groupEq, group] using ingress
                  rw [hdisc] at hign'
                  have htg : Tcp.take_general mem s net bytes syns ce now = ok (.Ignored, sClk) :=
                    TcpLayerTakeGeneral.of_run mem (.ignored hsc hdec hsg hign')
                  exact htake_arr .Ignored sClk group (htwc.trans htg)
                · exact discardGroup group
              let ev : TcpProtoSpec.HostCalls.CallsEv Msg := .host (.ignored t arr)
              have hnd' : TcpProtoSpec.HostCalls.NonDecreasing (l ++ [ev]) :=
                nonDecreasing_snoc cfgOf secret tolPpm cfg hnd rfl ht_ge
              have hoq' : TcpProtoSpec.HostCalls.owedState (l ++ [ev]) = some { replies := q, aborts := [] } := by
                unfold TcpProtoSpec.HostCalls.owedState at hoq ⊢
                rw [TcpProtoSpec.HostCalls.owedFrom_append, hoq]; rfl
              have hprs' : TcpProtoSpec.HostCalls.pendingReports (l ++ [ev]) = some [] := by
                unfold TcpProtoSpec.HostCalls.pendingReports at hprs ⊢
                rw [TcpProtoSpec.HostCalls.pendingReportsFrom_append, hprs]; rfl
              have hnc' : HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog (l ++ [ev])) := by
                rw [TcpProtoSpec.HostCalls.toHostLog_append]
                intro x hx
                rcases List.mem_append.mp hx with hx | hx
                · exact hnc x hx
                · simp only [ev, TcpProtoSpec.HostCalls.toHostLog, List.mem_singleton] at hx
                  subst hx
                  exact ⟨trivial, rfl, hacc, ingress⟩
              have hk' : Kept rfc rd (l ++ [ev]) (h ++ .below (.Upward (.Transport proto dg)) :: answer .Done) :=
                kept_step cfgOf secret tolPpm cfg hk (allowedOf hnc' hoq' hprs' hnd')
                  (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.below, TcpProtoSpec.HostForm.HostEv.below,
                        TcpProtoSpec.HostCalls.hostBelowToCalls, tookBelow, answer, hbelow_eq, arr, segIn])
                  (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.above, TcpProtoSpec.HostForm.HostEv.above,
                        tookAbove, answer])
                  (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.up, TcpProtoSpec.HostForm.HostEv.up,
                        ups, answer])
                  (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.down, TcpProtoSpec.HostForm.HostEv.down,
                        downs, answer])
              exact ⟨.Done, sClk, harr, trivial, Or.inl ⟨[ev],
                ⟨q, hcl_clk, hsClk_rep.trans hrep_s, hdef_clk, hqm_clk, hoq', hprs', hnd', hnc', hclkA ev rfl, hk'⟩,
                (fun e' he' t' ht' => by rw [List.mem_singleton] at he'; subst he'; cases ht'; rfl),
                (fun _ => recov hnc' hoq' hprs' hnd' _), (fun h => by cases h), (fun _ h => by cases h)⟩⟩
            | false =>
              obtain ⟨broadcast, hdisc⟩ := Bool.or_eq_false_iff.mp ingress
              have unicast := groupEq.symm.trans broadcast
              rw [hdisc] at hign'
              let ts_p : Bool := sg.stamps.isSome
              let ts_e : U32 := match sg.stamps with | none => 0#u32 | some p => p.1
              have hts_e : ts_e = TcpLayerTakeGeneral.stampEcr sg := by
                dsimp only [ts_e, TcpLayerTakeGeneral.stampEcr]
                rcases sg.stamps with _ | ⟨v, e⟩ <;> rfl
              have hfind := find_for_closed hRows' sClk n hcl_clk net
                decoded.fields.source_port decoded.fields.destination_port
              by_cases hfull : s.owed_len.val = cap
              · -- Closed-port queue full: Untaken + OwesPrepare + controlOnly (Form 2 Option C)
                have heq_full : sClk.owed_len = Slice.len (lw.view sClk.owed) :=
                  UScalar.eq_of_val_eq (by rw [Slice.len_val, hqm_clk.cap_eq, hsClk_len]; exact hfull)
                have htg : Tcp.take_general mem s net bytes syns ce now = ok (.Untaken, sClk) :=
                  TcpLayerTakeGeneral.of_run mem
                    (.kept hsc hdec hsg hign' (.untaken hfind (cookie_overflow_closed hRows' sClk n hcl_clk _ _ _ _ _) (lw.as_ref _) heq_full))
                have hpos : s.owed_len > 0#usize := by
                  show (0#usize).val < s.owed_len.val; simp; have := hqm.cap_pos; omega
                have hdm : s.deferred_mask = 0#u8 ∨ s.deferred_mask = DEFERRED_OWED :=
                  hdef_s.imp id And.left
                have hsClk_start : sClk.owed_start = s.owed_start := by dsimp [sClk]; split <;> rfl
                have hst_lt : sClk.owed_start.val < (lw.view sClk.owed).length := by
                  rw [hqm_clk.cap_eq]; exact hqm_clk.start_lt
                obtain ⟨o, ho, -⟩ := ok_of_spec (Slice.index_usize_spec (lw.view sClk.owed) sClk.owed_start hst_lt)
                have ho_s : Slice.index_usize (lw.view s.owed) s.owed_start = ok o := by
                  simpa [hsClk_owed, hsClk_start] using ho
                have hmss := (hqm.head_syn_mss (by have := hqm.q_len; have h' : (0#usize).val < s.owed_len.val := hpos; simp at h'; omega) ho_s)
                obtain ⟨rq, hrq, -, -, -, -⟩ := send_of_owed_facts o
                have howes : OwesPrepare (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple mem) s now ∨
                    HeldBack (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple mem) s now := by
                  by_cases hheld : s.deferred_mask = DEFERRED_OWED ∧ s.deferred_at = (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock) ∧ (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock).val < seq.FAR.val - 1
                  · -- held: `unblocked` clears the deferral, then `prepare` answers the head
                    right
                    let s1 : Tcp M Bf Rn Rw Ow := { s with deferred_mask := 0#u8, deferred_at := seq.FAR }
                    have hne0' : ¬ ((0#u8 : U8) = DEFERRED_OWED) := by rewrite [DEFERRED_OWED_eq]; decide
                    obtain ⟨t', dm', da', hclen, -, -⟩ :=
                      choose_len_closed_owed hRows' lw s1 n now o hcl hpos ho_s (Or.inl rfl)
                        (fun h => absurd h hne0') hmss
                    exact ⟨s1, unblocked_owed s hheld.1,
                      ⟨_, _, prepare_of_choose_len_reset lw hclen rfl (by split <;> exact ho_s) hrq⟩⟩
                  · left
                    obtain ⟨t', dm', da', hclen, -, -⟩ :=
                      choose_len_closed_owed hRows' lw s n now o hcl hpos ho_s hdm (fun h1 h2 => Classical.byContradiction fun hc => hheld ⟨h1, h2, Nat.lt_of_not_le hc⟩) hmss
                    exact ⟨_, _, prepare_of_choose_len_reset lw hclen rfl (by split <;> exact ho_s) hrq⟩
                have harr := htake_arr .Untaken sClk unicast (htwc.trans htg)
                have hctrl : rfc.controlOnly l (rd.below (downs h) (.record (.Upward (.Transport proto dg)))) := by
                  rw [hbelow_eq]
                  obtain ⟨cs, hreads, -⟩ := hostFinished_of_noConn cfgOf secret tolPpm cfg hnc hnd
                  refine ⟨cs, hreads, Or.inl ⟨?_, ?_⟩⟩ <;>
                    simp [TcpProtoSpec.HostForm.held, names_nil_of_noConn hnc]
                -- the call steps the clock and offers nothing: it logs a clock tick
                let tick : TcpProtoSpec.HostCalls.CallsEv Msg := .clockTick t
                have hTick := tickOf t ht_ge hnc hoq hprs hnd
                have hoqT : TcpProtoSpec.HostCalls.owedState (l ++ [tick]) =
                    some { replies := q, aborts := [] } := hTick.1
                have hprsT : TcpProtoSpec.HostCalls.pendingReports (l ++ [tick]) = some [] := hTick.2.1
                have hndT : TcpProtoSpec.HostCalls.NonDecreasing (l ++ [tick]) := hTick.2.2.1
                have hncT : HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog (l ++ [tick])) := hTick.2.2.2
                have hk' : Kept rfc rd (l ++ [tick]) (h ++ [.offered (.Upward (.Transport proto dg))]) :=
                  kept_step cfgOf secret tolPpm cfg hk (allowedOf hncT hoqT hprsT hndT)
                    (by simp [tick, TcpProtoSpec.HostCalls.CallsEv.below, tookBelow])
                    (by simp [tick, TcpProtoSpec.HostCalls.CallsEv.above, tookAbove])
                    (by simp [tick, TcpProtoSpec.HostCalls.CallsEv.up, ups])
                    (by simp [tick, TcpProtoSpec.HostCalls.CallsEv.down, downs])
                exact ⟨.Done, sClk, harr, trivial, Or.inr ⟨rfl, howes, hctrl, [tick],
                  ⟨q, hcl_clk, hsClk_rep.trans hrep_s, hdef_clk, hqm_clk, hoqT, hprsT, hndT, hncT,
                    hclkA tick rfl, hk'⟩,
                  (fun e' he' t' ht' => by rw [List.mem_singleton] at he'; subst he'; cases ht'; rfl),
                  (fun _ => recov hncT hoqT hprsT hndT _)⟩⟩
              · have hlt_cap : sClk.owed_len.val < cap := by have := hqm_clk.len_le; rw [hsClk_len] at *; omega
                have hne_full : ¬ (sClk.owed_len = Slice.len (lw.view sClk.owed)) := fun e => by
                  have := congrArg UScalar.val e; rw [Slice.len_val, hqm_clk.cap_eq] at this; omega
                obtain ⟨ends, hends⟩ : ∃ ends, ends_of net decoded.fields.source_port
                    decoded.fields.destination_port = ok ends := by
                  cases net <;> exact ⟨_, rfl⟩
                have hends_net : netOf ends.network = netSwap (netOf net) := by
                  cases net <;> simp only [TcpEffect.ends_of_eq] at hends <;> obtain rfl := ok_inj hends <;> rfl
                have hends_dest : arr.destination = localAddrOf ends.network := by
                  rcases hfam with ⟨a, b, rfl, rfl, rfl⟩ | ⟨a, b, rfl, rfl, rfl⟩ <;>
                    simp only [TcpEffect.ends_of_eq] at hends <;> obtain rfl := ok_inj hends <;> rfl
                have hends_src : arr.source = remoteAddrOf ends.network := by
                  rcases hfam with ⟨a, b, rfl, rfl, rfl⟩ | ⟨a, b, rfl, rfl, rfl⟩ <;>
                    simp only [TcpEffect.ends_of_eq] at hends <;> obtain rfl := ok_inj hends <;> rfl
                have hends_ports : UInt16.ofNat ends.local_port.val = seg.header.dstPort ∧
                    UInt16.ofNat ends.remote_port.val = seg.header.srcPort := by
                  cases net <;> simp only [TcpEffect.ends_of_eq] at hends <;> obtain rfl := ok_inj hends <;>
                    simp [hseg_hdr]
                obtain ⟨rep, hrep_fn, hrf_rst, hrf_ack, hrf_noack⟩ :=
                  TcpLayerDispatch.reset_for_spec sg seg hseg_seq hseg_flags hseg_text htext_lt
                by_cases hrep_none : rep = .None
                · subst hrep_none
                  obtain ⟨s', howe, hqm', hrows', hrep', hdef'⟩ :=
                    owe_none_spec lw hqm_clk hlt_cap ends ts_p 0#u32 ts_e
                  have hs'c : s'.clock = sClk.clock :=
                    TcpLayerTopClock.owe_none_clock mem _ _ _ _ _ _ _ howe
                  have htg : Tcp.take_general mem s net bytes syns ce now = ok (.Closed, s') :=
                    TcpLayerTakeGeneral.of_run mem (.kept hsc hdec hsg hign'
                      (.closed hfind (cookie_overflow_closed hRows' sClk n hcl_clk _ _ _ _ _) (lw.as_ref _) hne_full hends hrep_fn (by rw [← hts_e]; exact howe)))
                  have harr := htake_arr .Closed s' unicast (htwc.trans htg)
                  have hrst_true : seg.header.flags.rst = true := by
                    cases hr : seg.header.flags.rst with
                    | true => rfl
                    | false =>
                      exfalso
                      cases ha : seg.header.flags.ack with
                      | true => cases hrf_ack hr ha
                      | false => obtain ⟨a, heq, -⟩ := hrf_noack hr ha; cases heq
                  have hcl_ok : TcpProtoSpec.ClosedOk arr.arrival none := by
                    simp [TcpProtoSpec.ClosedOk, TcpProtoSpec.HostForm.Arriving.arrival, arr, hdisc, hrst_true]
                  let ev : TcpProtoSpec.HostCalls.CallsEv Msg := .host (.closed t arr none)
                  have hnd' : TcpProtoSpec.HostCalls.NonDecreasing (l ++ [ev]) :=
                    nonDecreasing_snoc cfgOf secret tolPpm cfg hnd rfl ht_ge
                  have hoq' : TcpProtoSpec.HostCalls.owedState (l ++ [ev]) = some { replies := q, aborts := [] } := by
                    unfold TcpProtoSpec.HostCalls.owedState at hoq ⊢
                    rw [TcpProtoSpec.HostCalls.owedFrom_append, hoq]; rfl
                  have hprs' : TcpProtoSpec.HostCalls.pendingReports (l ++ [ev]) = some [] := by
                    unfold TcpProtoSpec.HostCalls.pendingReports at hprs ⊢
                    rw [TcpProtoSpec.HostCalls.pendingReportsFrom_append, hprs]; rfl
                  have hnc' : HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog (l ++ [ev])) := by
                    rw [TcpProtoSpec.HostCalls.toHostLog_append]
                    intro x hx
                    rcases List.mem_append.mp hx with hx | hx
                    · exact hnc x hx
                    · simp only [ev, TcpProtoSpec.HostCalls.toHostLog, List.mem_singleton] at hx
                      subst hx
                      exact ⟨trivial, rfl, hacc, trivial,
                        ⟨by simp [TcpProtoSpec.HostForm.held, TcpProtoSpec.HostForm.names],
                         by simp [TcpProtoSpec.HostForm.held, TcpProtoSpec.HostForm.names], hcl_ok⟩⟩
                  have hk' : Kept rfc rd (l ++ [ev]) (h ++ .below (.Upward (.Transport proto dg)) :: answer .Done) :=
                    kept_step cfgOf secret tolPpm cfg hk (allowedOf hnc' hoq' hprs' hnd')
                      (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.below, TcpProtoSpec.HostForm.HostEv.below,
                            TcpProtoSpec.HostCalls.hostBelowToCalls, tookBelow, answer, hbelow_eq, arr, segIn])
                      (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.above, TcpProtoSpec.HostForm.HostEv.above,
                            tookAbove, answer])
                      (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.up, TcpProtoSpec.HostForm.HostEv.up,
                            ups, answer])
                      (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.down, TcpProtoSpec.HostForm.HostEv.down,
                            downs, answer])
                  exact ⟨.Done, s', harr, trivial, Or.inl ⟨[ev],
                    ⟨q, hrows' ▸ hcl_clk, hrep'.trans (hsClk_rep.trans hrep_s),
                      hdef_clk.imp (fun h => hdef'.trans h)
                        (fun ⟨h1, h2⟩ => ⟨hdef'.trans h1, by have := hqm_clk.q_len; have := hqm'.q_len; omega⟩),
                      hqm', hoq', hprs', hnd', hnc', (by rw [hs'c]; exact hclkA ev rfl), hk'⟩,
                    (fun e' he' t' ht' => by rw [List.mem_singleton] at he'; subst he'; cases ht'; rfl),
                    (fun _ => recov hnc' hoq' hprs' hnd' _), (fun h => by cases h), (fun _ h => by cases h)⟩⟩
                · have hrst_false : seg.header.flags.rst = false := by
                    cases hr : seg.header.flags.rst with
                    | false => rfl
                    | true => exact absurd (hrf_rst hr) hrep_none
                  obtain ⟨s', o, howe, ho_ends, ho_rep, hqm', hrows', hrep', hdef', hs'c⟩ :=
                    owe_push_spec lw hqm_clk hlt_cap ends rep hrep_none ts_p 0#u32 ts_e arr hends_dest hends_src
                      (TcpEffect.reset_for_not_advise hrep_fn)
                  have htg : Tcp.take_general mem s net bytes syns ce now = ok (.Closed, s') :=
                    TcpLayerTakeGeneral.of_run mem (.kept hsc hdec hsg hign'
                      (.closed hfind (cookie_overflow_closed hRows' sClk n hcl_clk _ _ _ _ _) (lw.as_ref _) hne_full hends hrep_fn (by rw [← hts_e]; exact howe)))
                  have harr := htake_arr .Closed s' unicast (htwc.trans htg)
                  have hrep_ok : TcpProtoSpec.HostForm.ReplyOk arr (some (owedSentSeg o, owedBytes o)) :=
                    ⟨netOf o.ends.network, by rw [ho_ends, hends_net]; exact hnet_pair _ _, owed_encodes o⟩
                  have hrst_ok : TcpProtoSpec.RstFormOk seg (owedSentSeg o) :=
                    owed_rstFormOk sg seg rep o hseg_seq hseg_ack hseg_flags hseg_text htext_lt
                      hrst_false hrep_fn (by rw [ho_ends]; exact hends_ports)
                      (by cases rep <;> exact ho_rep)
                  have hcl_ok : TcpProtoSpec.ClosedOk arr.arrival (some (owedSentSeg o)) := by
                    rw [TcpProtoSpec.ClosedOk, hdisc, broadcast]
                    simp only [TcpProtoSpec.HostForm.Arriving.arrival, arr, hrst_false,
                      Bool.or_false, Bool.false_eq_true, ↓reduceIte]
                    exact ⟨owedSentSeg o, rfl, hrst_ok⟩
                  let ev : TcpProtoSpec.HostCalls.CallsEv Msg :=
                    .closedOwe t arr (owedSentSeg o) (owedBytes o)
                  have hnd' : TcpProtoSpec.HostCalls.NonDecreasing (l ++ [ev]) :=
                    nonDecreasing_snoc cfgOf secret tolPpm cfg hnd rfl ht_ge
                  have hoq' : TcpProtoSpec.HostCalls.owedState (l ++ [ev]) =
                      some { replies := q ++ [.reply arr (owedSentSeg o) (owedBytes o)], aborts := [] } := by
                    unfold TcpProtoSpec.HostCalls.owedState at hoq ⊢
                    rw [TcpProtoSpec.HostCalls.owedFrom_append, hoq]
                    rfl
                  have hprs' : TcpProtoSpec.HostCalls.pendingReports (l ++ [ev]) = some [] := by
                    unfold TcpProtoSpec.HostCalls.pendingReports at hprs ⊢
                    rw [TcpProtoSpec.HostCalls.pendingReportsFrom_append, hprs]; rfl
                  have hnc' : HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog (l ++ [ev])) := by
                    rw [TcpProtoSpec.HostCalls.toHostLog_append]
                    intro x hx
                    rcases List.mem_append.mp hx with hx | hx
                    · exact hnc x hx
                    · simp only [ev, TcpProtoSpec.HostCalls.toHostLog, List.mem_singleton] at hx
                      subst hx
                      exact ⟨trivial, rfl, hacc, hrep_ok,
                        ⟨by simp [TcpProtoSpec.HostForm.held, TcpProtoSpec.HostForm.names],
                         by simp [TcpProtoSpec.HostForm.held, TcpProtoSpec.HostForm.names], hcl_ok⟩⟩
                  have hk' : Kept rfc rd (l ++ [ev]) (h ++ .below (.Upward (.Transport proto dg)) :: answer .Done) :=
                    kept_step cfgOf secret tolPpm cfg hk (allowedOf hnc' hoq' hprs' hnd')
                      (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.below, tookBelow, answer,
                            hbelow_eq, arr, segIn])
                      (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.above, tookAbove, answer])
                      (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.up, ups, answer])
                      (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.down, downs, answer])
                  exact ⟨.Done, s', harr, trivial, Or.inl ⟨[ev],
                    ⟨q ++ [.reply arr (owedSentSeg o) (owedBytes o)],
                      hrows' ▸ hcl_clk, hrep'.trans (hsClk_rep.trans hrep_s),
                      hdef_clk.imp (fun h => hdef'.trans h)
                        (fun ⟨h1, _⟩ => ⟨hdef'.trans h1, by have := hqm'.q_len; simp at this; omega⟩),
                      hqm', hoq', hprs', hnd', hnc', (by rw [hs'c]; exact hclkA ev rfl), hk'⟩,
                    (fun e' he' t' ht' => by rw [List.mem_singleton] at he'; subst he'; cases ht'; rfl),
                    (fun _ => recov hnc' hoq' hprs' hnd' _), (fun h => by cases h), (fun _ h => by cases h)⟩⟩
    · -- pull
      intro s l h now ⟨q, hcl, hrep_s, hdef_s, hqm, hoq, hprs, hnd, hnc, hclk, hk⟩
      have hpull : Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.pull
          mem s now = ok (.Nothing, s) := by
        simp only [TcpEffect.Tcp.takes_pull_eq]
        simp [hrep_s]
      refine ⟨.Nothing, s, [], hpull, ?_, (fun _ he => by cases he),
        (fun _ => by rw [List.append_nil]; exact recov hnc hoq hprs hnd _),
        (fun _ h => by cases h)⟩
      rw [List.append_nil, show pulled (Bl := Bl) (Ab := Ab) (Rq := fictionet_core.layer.NoUnit)
        (Ur := Ur) (Rd := Rd) (Rf := Rf) (Q := Empty) (A := Empty) (N := Nr) .Nothing = [] from rfl,
        List.append_nil]
      exact ⟨q, hcl, hrep_s, hdef_s, hqm, hoq, hprs, hnd, hnc, hclk, hk⟩
    · -- prepare
      intro s l h now hrel0
      refine Machines.Calls.prepare_of_plain (sizedDown := fun _ _ => True) (fun _ h => h)
        (fun _ _ _ _ ⟨q, a1, a2, a3, a4, a5, a6, a7, a8, a9, hk⟩ =>
          ⟨q, a1, a2, a3, a4, a5, a6, a7, a8, a9, hk.deferred (fun _ => rfl)⟩) ?_
      obtain ⟨q, hcl, hrep_s, hdef_s, hqm, hoq, hprs, hnd, hnc, hclk, hk⟩ := hrel0
      cases q with
      | nil =>
        have hlen0 : s.owed_len = 0#usize := UScalar.eq_of_val_eq (by have := hqm.q_len; simp at this ⊢; omega)
        have hnotpos : ¬ (s.owed_len > 0#usize) := by rw [hlen0]; decide
        have hdef0 : s.deferred_mask = 0#u8 :=
          hdef_s.resolve_right (fun ⟨_, h⟩ => by rw [hlen0] at h; simp at h)
        obtain ⟨t', hloop, hcl'⟩ := choose_len_loop1_closed_or_empty hRows' n (TcpLayerStepClock.clockAt now) s hcl
        have hclen : Tcp.choose_len mem s now = ok (none, { s with rows := t', prepared := .Nothing }) := by
          simp only [TcpEffect.Tcp.choose_len_eq]
          rw [TcpLayerStepClock.clock_at_eq, bind_ok]
          have hcond_f : ((s.owed_len > 0#usize) || (s.deferred_mask != 0#u8)) = false := by
            simp [hnotpos, hdef0]
          simp only [hcond_f, Bool.false_eq_true, ↓reduceIte, hcl.1, bind_ok]
          exact hloop
        let s1 : Tcp M Bf Rn Rw Ow := { s with rows := t', prepared := .Nothing }
        have hprep : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
            mem s now = ok (none, s1) := by
          simp only [TcpEffect.Tcp.layer_prepare_eq]
          simp only [hclen, bind_ok, uncurry, s1]
        have hqm1 : QueueMatch lw cap s1 [] :=
          (hqm.frame rfl rfl rfl)
        refine ⟨none, s1, [], hprep, ?_, (fun _ he => by cases he),
          (fun _ h => by cases h),
          fun _ => ⟨fun _ => by rw [List.append_nil]; exact recov hnc hoq hprs hnd _,
            fun _ => ⟨fun _ _ _ hdue => hdue, fun _ _ _ _ => ?_⟩⟩⟩
        · rw [List.append_nil]
          exact ⟨[], hcl', hrep_s, Or.inl hdef0, hqm1, hoq, hprs, hnd, hnc, hclk, hk⟩
        · rw [List.append_nil]
          obtain ⟨cs, hreads, -, -⟩ := hostFinished_of_noConn cfgOf secret tolPpm cfg hnc hnd
          have hnames := names_nil_of_noConn hnc
          exact ⟨⟨cs, hreads,
            (fun nm hm => by rw [hnames] at hm; cases hm),
            (fun nm hm => by rw [hnames] at hm; cases hm)⟩, hoq, hprs, hnd,
            unmatchedIcmp_of_noConn hnc, hostThrottle_of_noConn hnc⟩
      | cons head rest =>
        have h0_raw := hqm.entry 0 (by simp)
        obtain ⟨a, r, bs, hhead_eq, -, -, -, -⟩ := h0_raw
        simp only [List.getElem_cons_zero] at hhead_eq
        subst hhead_eq
        have hpos : s.owed_len > 0#usize := by
          have := hqm.q_len; simp at this
          show (0#usize).val < s.owed_len.val; simp; omega
        have hdm : s.deferred_mask = 0#u8 ∨ s.deferred_mask = DEFERRED_OWED :=
          hdef_s.imp id And.left
        let sClk : Tcp M Bf Rn Rw Ow := if TcpLayerStepClock.clockAt now > s.clock then { s with clock := TcpLayerStepClock.clockAt now } else s
        have hsClk_rep : sClk.reports_owed = s.reports_owed := by dsimp [sClk]; split <;> rfl
        have hsClk_len : sClk.owed_len = s.owed_len := by dsimp [sClk]; split <;> rfl
        have hsClk_owed : sClk.owed = s.owed := by dsimp [sClk]; split <;> rfl
        have hsClk_start : sClk.owed_start = s.owed_start := by dsimp [sClk]; split <;> rfl
        have hqm_clk : QueueMatch lw cap sClk (.reply a r bs :: rest) := hclk_qm s _ now hqm
        have hst_lt : sClk.owed_start.val < (lw.view sClk.owed).length := by
          rw [hqm_clk.cap_eq]; exact hqm_clk.start_lt
        obtain ⟨o, ho, hov⟩ := ok_of_spec (Slice.index_usize_spec (lw.view sClk.owed) sClk.owed_start hst_lt)
        have ho_s : Slice.index_usize (lw.view s.owed) s.owed_start = ok o := by
          simpa [hsClk_owed, hsClk_start] using ho
        -- `prepare` steps the clock: it logs a clock tick at the call's clock
        let tick : TcpProtoSpec.HostCalls.CallsEv Msg := .clockTick (rfc.clock l now)
        have hTick := tickOf (rfc.clock l now) (Nat.le_max_right _ _) hnc hoq hprs hnd
        have hoqT : TcpProtoSpec.HostCalls.owedState (l ++ [tick]) =
            some { replies := .reply a r bs :: rest, aborts := [] } := hTick.1
        have hprsT : TcpProtoSpec.HostCalls.pendingReports (l ++ [tick]) = some [] := hTick.2.1
        have hndT : TcpProtoSpec.HostCalls.NonDecreasing (l ++ [tick]) := hTick.2.2.1
        have hncT : HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog (l ++ [tick])) := hTick.2.2.2
        have hkT : Kept rfc rd (l ++ [tick]) h := by
          have hk1 := kept_step cfgOf secret tolPpm cfg (xs := []) hk (allowedOf hncT hoqT hprsT hndT)
            (by simp [tick, TcpProtoSpec.HostCalls.CallsEv.below, tookBelow])
            (by simp [tick, TcpProtoSpec.HostCalls.CallsEv.above, tookAbove])
            (by simp [tick, TcpProtoSpec.HostCalls.CallsEv.up, ups])
            (by simp [tick, TcpProtoSpec.HostCalls.CallsEv.down, downs])
          rwa [List.append_nil] at hk1
        have hsClk_c : sClk.clock = TcpLayerStepClock.effNow s now := TcpLayerStepClock.stepped_clock s now
        have hclkT : sClk.clock.val ≤ max (rfc.latest (l ++ [tick])) s₀.clock.val ∧
            rfc.latest (l ++ [tick]) < seq.FAR.val :=
          clkStep now sClk hclk hsClk_c rfl
        have hatT : rfc.At (rfc.clock l now) [tick] := fun e' he' t'' ht'' => by
          rw [List.mem_singleton] at he'; subst he'; cases ht''; rfl
        by_cases hheld : s.deferred_mask = DEFERRED_OWED ∧ s.deferred_at = (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock) ∧ (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock).val < seq.FAR.val - 1
        · -- held: the deferred head waits; `prepare` answers nothing
          obtain ⟨hdmo, hat, hbelow⟩ := hheld
          obtain ⟨t', hprep, hcl'⟩ := prepare_closed_held hRows' s n now hcl hpos hdmo hat hbelow
          let s1 : Tcp M Bf Rn Rw Ow := { sClk with rows := t', prepared := .Nothing }
          have hprep1 : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
              mem s now = ok (none, s1) := hprep
          have hsClk_dm : sClk.deferred_mask = s.deferred_mask := by dsimp [sClk]; split <;> rfl
          have hpos1 : s1.owed_len > 0#usize := by
            show sClk.owed_len > 0#usize; rw [hsClk_len]; exact hpos
          have hpos1v : 0 < s1.owed_len.val := hpos1
          have hdm1 : s1.deferred_mask = DEFERRED_OWED := by
            show sClk.deferred_mask = _; rw [hsClk_dm]; exact hdmo
          have hclk1 : s1.clock = s1.deferred_at := by
            show sClk.clock = sClk.deferred_at
            dsimp only [sClk]
            by_cases hgt : TcpLayerStepClock.clockAt now > s.clock
            · simp only [hgt, ↓reduceIte] at hat ⊢; exact hat.symm
            · simp only [hgt, ↓reduceIte] at hat ⊢; exact hat.symm
          have hqm1 : QueueMatch lw cap s1 (.reply a r bs :: rest) :=
            (hqm_clk.frame rfl rfl rfl)
          refine ⟨none, s1, [tick], hprep1, ?_, hatT, (fun _ h => by cases h),
            fun _ => ⟨fun _ => recov hncT hoqT hprsT hndT _,
              fun _ => ⟨fun _ _ _ hdue => hdue, fun w hw hmax _ => ?_⟩⟩⟩
          · exact ⟨.reply a r bs :: rest, hcl', hsClk_rep.trans hrep_s,
              Or.inr ⟨hdm1, hpos1v⟩, hqm1, hoqT, hprsT, hndT, hncT, hclkT, hkT⟩
          · exfalso
            obtain ⟨w0, hw0, hw0v⟩ := wake_closed_held hRows' lw s1 n hcl' hpos1 hdm1 hclk1
            have hw1 : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake mem s1 = ok w := hw
            rw [hw0] at hw1
            have hwv : w.val = seq.FAR.val - 1 := by rw [← ok_inj hw1]; exact hw0v
            have hF := seq.FAR_val_max
            have hF2 := seq.FAR_val
            omega
        obtain ⟨t', dm', da', hclen, hcl', hdm'⟩ :=
          choose_len_closed_owed hRows' lw s n now o hcl hpos ho_s hdm (fun h1 h2 => Classical.byContradiction fun hc => hheld ⟨h1, h2, Nat.lt_of_not_le hc⟩) (hqm.head_syn_mss (by have := hqm.q_len; have h' : (0#usize).val < s.owed_len.val := hpos; simp at h'; omega) ho_s)
        obtain ⟨rq, hrq, hrq_src, hrq_dst, hrq_proto, hrq_len⟩ := send_of_owed_facts o
        have h0' := hqm_clk.entry 0 (by simp)
        have hmod0 : (sClk.owed_start.val + 0) % cap = sClk.owed_start.val := by
          simp [Nat.mod_eq_of_lt hqm_clk.start_lt]
        simp only [List.getElem_cons_zero, hmod0, ← hov] at h0'
        obtain ⟨a', r', bs', hq0', h01, h02, h03, h04⟩ := h0'
        cases hq0'
        have h0 : r = owedSentSeg o ∧ bs = owedBytes o ∧
            a.destination = localAddrOf o.ends.network ∧ a.source = remoteAddrOf o.ends.network :=
          ⟨h01, h02, h03, h04⟩
        let hd : fictionet_core.layer.Header Rd :=
          { len := owedLen o, requested := rq, least := 0#usize }
        let s1 : Tcp M Bf Rn Rw Ow :=
          { sClk with rows := t', deferred_mask := dm', deferred_at := da', prepared := .Reset }
        have hs1_sc : Tcp.step_clock mem s1 now = ok (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock, s1) := by
          rw [TcpLayerStepClock.step_clock_ite]
          by_cases hgt : TcpLayerStepClock.clockAt now > s.clock
          · have hnot : ¬ (TcpLayerStepClock.clockAt now > TcpLayerStepClock.clockAt now) := fun h => Nat.lt_irrefl _ h
            simp [s1, sClk, hgt, hnot]
          · simp [s1, sClk, hgt]
        have hprep : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
            mem s now = ok (some hd, s1) := by
          simp only [TcpEffect.Tcp.layer_prepare_eq]
          change Tcp.choose_len mem s now = ok (some (owedLen o), s1) at hclen
          simp only [hclen, bind_ok, uncurry, s1, hd, lw.as_ref, ho, hrq]
        have hqm1 : QueueMatch lw cap s1 (.reply a r bs :: rest) :=
          (hqm_clk.frame rfl rfl rfl)
        have hclr : (dm' &&& ~~~DEFERRED_OWED) = 0#u8 := by
          rcases hdm' with rfl | rfl <;> (rewrite [DEFERRED_OWED_eq]; decide)
        have hset : (dm' ||| DEFERRED_OWED) = DEFERRED_OWED := by
          rcases hdm' with rfl | rfl <;> (rewrite [DEFERRED_OWED_eq]; decide)
        have hpos1 : 0 < s1.owed_len.val := by dsimp [s1]; rw [hsClk_len]; exact hpos
        refine ⟨some hd, s1, [tick], hprep, ?_, hatT,
          fun hd' hhd => ?_, fun h => by cases h⟩
        · exact ⟨.reply a r bs :: rest, hcl', hsClk_rep.trans hrep_s,
            hdm'.imp id (fun h => ⟨h, hpos1⟩), hqm1, hoqT, hprsT, hndT, hncT, hclkT, hkT⟩
        · obtain rfl := Option.some.inj hhd
          have hhd_len : hd.len.val = (owedLen o).val := rfl
          have hhd_le : hd.len.val ≤ TcpProtoSpec.maxIpPayload := by
            cases hts : o.ts_present <;>
              simp [hd, owedLen, hts, fictionet_proto_tcp.segment.FIXED_LEN, TcpProtoSpec.maxIpPayload]
          refine ⟨hhd_le, trivial, (fun _ => recov hncT hoqT hprsT hndT _),
            ?_, ?_, ?_⟩
          · -- emit
            intro out hout
            rw [hhd_len] at hout
            obtain ⟨o', s2, htake, hr_eq, hbs_eq, ha_dest, ha_src, hqm2, hrows2, hrep2, hdef2⟩ :=
              take_owed_pop_spec lw hqm1
            have ho_eq : o' = o := by
              simp only [TcpEffect.Tcp.take_owed_eq] at htake
              dsimp only [s1] at htake
              rw [lw.as_ref, bind_ok, ho, bind_ok] at htake
              obtain ⟨_, _, htake⟩ := bind_ok_inv htake
              obtain ⟨_, _, htake⟩ := bind_ok_inv htake
              simp only [lift, bind_ok] at htake
              split at htake <;> exact (Prod.mk.inj (ok_inj htake)).1.symm
            subst o'
            obtain ⟨out', hwr, hout'_len, hout'_octs, -⟩ := owed_write_spec o out hout
            have hmss : o.syn_mss = 0#u16 := hqm1.head_syn_mss (by simp) (by dsimp only [s1]; exact ho)
            have hwrite_reset : Tcp.write_reset mem s1 out = ok (s2, out') := by
              simp only [TcpEffect.Tcp.write_reset_eq]
              rw [htake, bind_ok]
              cases hts : o.ts_present <;>
                simp only [hts, hmss, bne_self_eq_false, TcpEffect.owed_wire_len_reset_eq hmss, Bool.false_eq_true, ↓reduceIte, fixed_len_add_12, owedLen,
                  fictionet_proto_tcp.segment.Summary.absent, lift, bind_ok, uncurry, uncurry_apply_pair] at hwr ⊢ <;>
                (rw [hwr]; simp only [bind_ok, uncurry_apply_pair, ite_self])
            let s3 : Tcp M Bf Rn Rw Ow := { s2 with prepared := .Nothing }
            have hemit : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit
                mem s1 now out = ok (s3, out') := by
              simp only [TcpEffect.Tcp.layer_emit_eq, TcpEffect.Tcp.write_chosen_eq]
              rw [hs1_sc, bind_ok]
              simp [s1, s3, hwrite_reset]
            let t' : Nat := rfc.clock (l ++ [tick]) now
            let ev : TcpProtoSpec.HostCalls.CallsEv Msg := .sendReply t' a r bs
            have ht'_ge : rfc.latest (l ++ [tick]) ≤ t' := Nat.le_max_right _ _
            have hnd' : TcpProtoSpec.HostCalls.NonDecreasing (l ++ [tick] ++ [ev]) :=
              nonDecreasing_snoc cfgOf secret tolPpm cfg hndT rfl ht'_ge
            have hoq' : TcpProtoSpec.HostCalls.owedState (l ++ [tick] ++ [ev]) =
                some { replies := rest, aborts := [] } := by
              unfold TcpProtoSpec.HostCalls.owedState at hoqT ⊢
              rw [TcpProtoSpec.HostCalls.owedFrom_append, hoqT]
              simp [TcpProtoSpec.HostCalls.owedFrom, TcpProtoSpec.HostCalls.owedStep, ev]
            have hprs' : TcpProtoSpec.HostCalls.pendingReports (l ++ [tick] ++ [ev]) = some [] := by
              unfold TcpProtoSpec.HostCalls.pendingReports at hprsT ⊢
              rw [TcpProtoSpec.HostCalls.pendingReportsFrom_append, hprsT]; rfl
            have hnc' : HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog (l ++ [tick] ++ [ev])) := by
              rw [TcpProtoSpec.HostCalls.toHostLog_append]
              simpa [TcpProtoSpec.HostCalls.toHostLog, ev] using hncT
            have hdown_ok : rd.down (.unit hd.requested out'.val) (.reply a.destination a.source bs) := by
              refine ⟨?_, ?_, hrq_proto, ?_, ?_⟩
              · rw [hrq_src, ha_dest]
              · rw [hrq_dst, ha_src]
              · rw [hrq_len]; exact hout'_len.symm
              · rw [hout'_octs, hbs_eq]
            have hk' : Kept rfc rd (l ++ [tick] ++ [ev]) (h ++ [.down (.unit hd.requested out'.val)]) := by
              exact kept_step cfgOf secret tolPpm cfg hkT (allowedOf hnc' hoq' hprs' hnd')
                (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.below, tookBelow])
                (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.above, tookAbove])
                (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.up, ups])
                (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.down, downs]; exact hdown_ok)
            have hqm3 : QueueMatch lw cap s3 rest :=
              (hqm2.frame rfl rfl rfl)
            have hs2c : s2.clock = s1.clock := TcpLayerTopClock.take_owed_clock mem s1 htake
            exact ⟨s3, out', [ev], hemit, by rw [hhd_len]; exact hout'_len,
              ⟨rest, hrows2 ▸ hcl', hrep2.trans (hsClk_rep.trans hrep_s),
                Or.inl (hdef2.trans hclr), hqm3, hoq', hprs', hnd', hnc',
                TcpLayerTopClock.clock_step rfc hclkT
                  (Nat.le_trans (Nat.le_of_eq (congrArg UScalar.val hs2c)) (Nat.le_max_right _ _)) rfl,
                hk'⟩,
              (fun e' he' t'' ht'' => by rw [List.mem_singleton] at he'; subst he'; cases ht''; rfl),
              (fun _ => recov hnc' hoq' hprs' hnd' _)⟩
          · -- unsent
            intro f
            obtain ⟨o', s2, htake, hr_eq, hbs_eq, ha_dest, ha_src, hqm2, hrows2, hrep2, hdef2⟩ :=
              take_owed_pop_spec lw hqm1
            have ho_eq : o' = o := by
              simp only [TcpEffect.Tcp.take_owed_eq] at htake
              dsimp only [s1] at htake
              rw [lw.as_ref, bind_ok, ho, bind_ok] at htake
              obtain ⟨_, _, htake⟩ := bind_ok_inv htake
              obtain ⟨_, _, htake⟩ := bind_ok_inv htake
              simp only [lift, bind_ok] at htake
              split at htake <;> exact (Prod.mk.inj (ok_inj htake)).1.symm
            subst ho_eq
            let s3 : Tcp M Bf Rn Rw Ow := { s2 with prepared := .Nothing }
            have huns : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent
                mem s1 now f = ok s3 := by
              change Tcp.unsent_chosen mem s1 now = _
              simp only [TcpEffect.Tcp.unsent_chosen_eq]
              rw [hs1_sc, bind_ok]
              simp [s1, s3, htake]
            let t' : Nat := rfc.clock (l ++ [tick]) now
            let ev : TcpProtoSpec.HostCalls.CallsEv Msg := .unsentReply t' a r bs (ipRefusalN f)
            have ht'_ge : rfc.latest (l ++ [tick]) ≤ t' := Nat.le_max_right _ _
            have hnd' : TcpProtoSpec.HostCalls.NonDecreasing (l ++ [tick] ++ [ev]) :=
              nonDecreasing_snoc cfgOf secret tolPpm cfg hndT rfl ht'_ge
            have hoq' : TcpProtoSpec.HostCalls.owedState (l ++ [tick] ++ [ev]) =
                some { replies := rest, aborts := [] } := by
              unfold TcpProtoSpec.HostCalls.owedState at hoqT ⊢
              rw [TcpProtoSpec.HostCalls.owedFrom_append, hoqT]
              simp [TcpProtoSpec.HostCalls.owedFrom, TcpProtoSpec.HostCalls.owedStep, ev]
            have hprs' : TcpProtoSpec.HostCalls.pendingReports (l ++ [tick] ++ [ev]) = some [] := by
              unfold TcpProtoSpec.HostCalls.pendingReports at hprsT ⊢
              rw [TcpProtoSpec.HostCalls.pendingReportsFrom_append, hprsT]; rfl
            have hnc' : HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog (l ++ [tick] ++ [ev])) := by
              rw [TcpProtoSpec.HostCalls.toHostLog_append]
              simpa [TcpProtoSpec.HostCalls.toHostLog, ev] using hncT
            have hdown_ok : rd.down (.request hd.requested) (.reply a.destination a.source bs) := by
              refine ⟨?_, ?_, hrq_proto, ?_⟩
              · rw [hrq_src, ha_dest]
              · rw [hrq_dst, ha_src]
              · rw [hrq_len, hbs_eq, owedBytes_len]
            have hk' : Kept rfc rd (l ++ [tick] ++ [ev]) (h ++ [.down (.request hd.requested), .unsent f]) := by
              exact kept_step cfgOf secret tolPpm cfg hkT (allowedOf hnc' hoq' hprs' hnd')
                (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.below, tookBelow, rd])
                (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.above, tookAbove])
                (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.up, ups])
                (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.down, downs]; exact hdown_ok)
            have hqm3 : QueueMatch lw cap s3 rest :=
              (hqm2.frame rfl rfl rfl)
            have hs2c : s2.clock = s1.clock := TcpLayerTopClock.take_owed_clock mem s1 htake
            exact ⟨s3, [ev], huns,
              ⟨rest, hrows2 ▸ hcl', hrep2.trans (hsClk_rep.trans hrep_s),
                Or.inl (hdef2.trans hclr), hqm3, hoq', hprs', hnd', hnc',
                TcpLayerTopClock.clock_step rfc hclkT
                  (Nat.le_trans (Nat.le_of_eq (congrArg UScalar.val hs2c)) (Nat.le_max_right _ _)) rfl,
                hk'⟩,
              (fun e' he' t'' ht'' => by rw [List.mem_singleton] at he'; subst he'; cases ht''; rfl),
              (fun _ => recov hnc' hoq' hprs' hnd' _)⟩
          · -- deferred: below the clock's ceiling marks DEFERRED_OWED and records
            -- deferred_at; at the ceiling drops the head, logged as `droppedReply`
            have hs1_sc' : Tcp.step_clock mem s1 now = ok (TcpLayerStepClock.effNow s now, s1) := hs1_sc
            have hp1 : s1.prepared = .Reset := rfl
            by_cases hbelow : (TcpLayerStepClock.effNow s now).val < seq.FAR.val - 1
            · have hlt : TcpLayerStepClock.effNow s now < 18446744073709551614#u64 := by
                have hf := seq.FAR_val
                show (TcpLayerStepClock.effNow s now).val < 18446744073709551614
                omega
              let s3 : Tcp M Bf Rn Rw Ow :=
                { s1 with
                  prepared := .Nothing, deferred_mask := DEFERRED_OWED,
                  deferred_at := TcpLayerStepClock.effNow s now }
              have hdef_call : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred
                  mem s1 now = ok s3 := by
                simp only [TcpEffect.Tcp.layer_deferred_eq, TcpEffect.Tcp.deferred_chosen_eq]
                rw [hs1_sc', bind_ok]
                simp only [uncurry_apply_pair, hp1, TcpLayerTopClock.far_sub_one_eq, bind_ok, hlt,
                  ↓reduceIte]
                simp [s1, s3, hset, lift]
              have hqm3 : QueueMatch lw cap s3 (.reply a r bs :: rest) :=
                (hqm1.frame rfl rfl rfl)
              refine ⟨s3, [], hdef_call, ?_, (fun _ he => by cases he),
                (fun _ => by simp only [List.append_nil]; exact recov hncT hoqT hprsT hndT _)⟩
              simp only [List.append_nil]
              exact ⟨.reply a r bs :: rest, hcl', hsClk_rep.trans hrep_s,
                Or.inr ⟨rfl, hpos1⟩, hqm3, hoqT, hprsT, hndT, hncT, hclkT, hkT⟩
            · have hge : ¬ TcpLayerStepClock.effNow s now < 18446744073709551614#u64 := by
                have hf := seq.FAR_val
                show ¬ (TcpLayerStepClock.effNow s now).val < 18446744073709551614
                omega
              obtain ⟨o', s2, htake, -, -, -, -, hqm2, hrows2, hrep2, hdef2⟩ :=
                take_owed_pop_spec lw hqm1
              have hs2c : s2.clock = s1.clock := TcpLayerTopClock.take_owed_clock mem s1 htake
              have hdef_call : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred
                  mem s1 now = ok { s2 with prepared := .Nothing } := by
                simp only [TcpEffect.Tcp.layer_deferred_eq, TcpEffect.Tcp.deferred_chosen_eq]
                rw [hs1_sc', bind_ok]
                simp only [uncurry_apply_pair, hp1, TcpLayerTopClock.far_sub_one_eq, bind_ok, hge,
                  ↓reduceIte]
                simp [htake]
              -- the call's clock is the ceiling, the only time the spec drops a reply
              have hceil : rfc.clock (l ++ [tick]) now = 18446744073709551614 :=
                TcpLayerTopClock.clock_ceiling rfc hclkT hclock
                  (by rw [hsClk_c]; exact Nat.le_trans (Nat.le_of_not_lt hbelow) (Nat.le_max_right _ _))
              let t' : Nat := rfc.clock (l ++ [tick]) now
              let ev : TcpProtoSpec.HostCalls.CallsEv Msg := .droppedReply t'
              have ht'_eq : t' = 18446744073709551614 := hceil
              have ht'_ge : rfc.latest (l ++ [tick]) ≤ t' := Nat.le_max_right _ _
              have hnd' : TcpProtoSpec.HostCalls.NonDecreasing (l ++ [tick] ++ [ev]) :=
                nonDecreasing_snoc cfgOf secret tolPpm cfg hndT rfl ht'_ge
              have hoq' : TcpProtoSpec.HostCalls.owedState (l ++ [tick] ++ [ev]) =
                  some { replies := rest, aborts := [] } := by
                unfold TcpProtoSpec.HostCalls.owedState at hoqT ⊢
                rw [TcpProtoSpec.HostCalls.owedFrom_append, hoqT]
                simp [TcpProtoSpec.HostCalls.owedFrom, TcpProtoSpec.HostCalls.owedStep, ev, ht'_eq]
              have hprs' : TcpProtoSpec.HostCalls.pendingReports (l ++ [tick] ++ [ev]) = some [] := by
                unfold TcpProtoSpec.HostCalls.pendingReports at hprsT ⊢
                rw [TcpProtoSpec.HostCalls.pendingReportsFrom_append, hprsT]; rfl
              have hnc' : HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog (l ++ [tick] ++ [ev])) := by
                rw [TcpProtoSpec.HostCalls.toHostLog_append]
                simpa [TcpProtoSpec.HostCalls.toHostLog, ev] using hncT
              have hk' : Kept rfc rd (l ++ [tick] ++ [ev]) h := by
                have hk1 := kept_step cfgOf secret tolPpm cfg (xs := []) hkT
                  (allowedOf hnc' hoq' hprs' hnd')
                  (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.below, tookBelow])
                  (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.above, tookAbove])
                  (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.up, ups])
                  (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.down, downs])
                rwa [List.append_nil] at hk1
              exact ⟨{ s2 with prepared := .Nothing }, [ev], hdef_call,
                ⟨rest, hrows2 ▸ hcl', hrep2.trans (hsClk_rep.trans hrep_s),
                  Or.inl (hdef2.trans hclr), hqm2.frame rfl rfl rfl, hoq', hprs', hnd', hnc',
                  TcpLayerTopClock.clock_step rfc hclkT
                    (Nat.le_trans (Nat.le_of_eq (congrArg UScalar.val hs2c)) (Nat.le_max_right _ _)) rfl,
                  hk'⟩,
                (fun e' he' t'' ht'' => by rw [List.mem_singleton] at he'; subst he'; cases ht''; rfl),
                (fun _ => recov hnc' hoq' hprs' hnd' _)⟩
    · -- unblocked
      intro s l h ⟨q, hcl, hrep_s, hdef_s, hqm, hoq, hprs, hnd, hnc, hclk, hk⟩
      rcases hdef_s with hdm0 | ⟨hdmo, hpos⟩
      · refine ⟨s, ?_, q, hcl, hrep_s, Or.inl hdm0, hqm, hoq, hprs, hnd, hnc, hclk, hk⟩
        show Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked mem s = ok s
        simp only [TcpEffect.Tcp.layer_unblocked_eq]
        simp [hdm0]
      · have hne0 : (DEFERRED_OWED != 0#u8) = true := by rewrite [DEFERRED_OWED_eq]; decide
        have hmor : (DEFERRED_OWED &&& DEFERRED_ROWS) = 0#u8 := by
          rewrite [DEFERRED_OWED_eq, DEFERRED_ROWS_eq]; decide
        let s1 : Tcp M Bf Rn Rw Ow := { s with deferred_mask := 0#u8, deferred_at := seq.FAR }
        have hunb : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
            mem s = ok s1 := by
          simp only [TcpEffect.Tcp.layer_unblocked_eq]
          simp only [TcpEffect.Tcp.clear_deferred_eq]
          simp [s1, hdmo, hne0, hmor, lift]
        have hqm1 : QueueMatch lw cap s1 q :=
          (hqm.frame rfl rfl rfl)
        exact ⟨s1, hunb, q, hcl, hrep_s, Or.inl rfl, hqm1, hoq, hprs, hnd, hnc, hclk, hk⟩
    · -- wake
      intro s l h ⟨q, hcl, _, hdef_s, hqm, hoq, hprs, hnd, hnc, _, _⟩
      have hm0 : (0#u8 &&& DEFERRED_OWED) = 0#u8 := by rewrite [DEFERRED_OWED_eq]; decide
      by_cases hpos : s.owed_len > 0#usize
      · rcases hdef_s with hdm0 | ⟨hdmo, _⟩
        · have hw : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake mem s = ok 0#u64 := by
            simp only [TcpEffect.Tcp.layer_wake_eq, TcpEffect.Tcp.earliest_eq]
            simp [hpos, hdm0, hm0, lift]
          exact ⟨0#u64, hw, fun _ t hnot => absurd (recov hnc hoq hprs hnd t) hnot⟩
        · have hmoo : (DEFERRED_OWED &&& DEFERRED_OWED) = DEFERRED_OWED := by
            rewrite [DEFERRED_OWED_eq]; decide
          have hne0 : (DEFERRED_OWED != 0#u8) = true := by rewrite [DEFERRED_OWED_eq]; decide
          have hne0' : ¬ (DEFERRED_OWED = 0#u8) := by rewrite [DEFERRED_OWED_eq]; decide
          obtain ⟨w, hw_ed, -⟩ := earliest_deferred_closed hRows' s n hcl hpos hdmo _ (lw.as_ref s.owed)
          have hw : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake mem s = ok w := by
            simp only [TcpEffect.Tcp.layer_wake_eq, TcpEffect.Tcp.earliest_eq]
            simp only [hdmo, hmoo, hne0, hne0', decide_false, lift, bind_ok, Bool.and_false,
              Bool.false_eq_true, ↓reduceIte, hw_ed]
          exact ⟨w, hw, fun _ t hnot => absurd (recov hnc hoq hprs hnd t) hnot⟩
      · have hdef0 : s.deferred_mask = 0#u8 :=
          hdef_s.resolve_right (fun ⟨_, h⟩ => hpos h)
        have hw : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake mem s = ok seq.FAR := by
          simp only [TcpEffect.Tcp.layer_wake_eq, TcpEffect.Tcp.earliest_eq]
          simp only [hpos, hdef0, hm0, lift, bind_ok, decide_false, Bool.false_and,
            bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hcl.1]
          simpa [hdef0, TcpLayerHostWalks.walk] using earliest_loop_closed hRows' s n hcl n.val 0#usize (by simp)
        exact ⟨seq.FAR, hw, fun _ t hnot => absurd (recov hnc hoq hprs hnd t) hnot⟩
    · -- progress
      refine ⟨fun _ => 0, fun s => s.owed_len.val, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- pull = .Taken impossible while reports_owed = false
        intro s l h now s' ⟨_, _, hrep_s, _, _, _, _, _, _, _, _⟩ hpull
        have hpull' : Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.pull
            mem s now = ok (.Nothing, s) := by
          simp only [TcpEffect.Tcp.takes_pull_eq]
          simp [hrep_s]
        have hpull0 : Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.pull
            mem s now = ok (.Taken, s') := hpull
        rw [hpull'] at hpull0
        simp only [Result.ok.injEq, Prod.mk.injEq] at hpull0
        cases hpull0.1
      · intro _ _ _ _ _ _ _; exact Nat.le_refl 0
      · intro _ _ _ _ _ _ _; exact Nat.le_refl 0
      · -- prepare = none ∧ pull = .Nothing ⇒ wake = seq.FAR = U64.max
        intro s l h now s' s'' w ⟨q, hcl, _, hdef_s, hqm, _, _, _, _, _, _⟩ hprep _ hwake hne hclock
        cases q with
        | nil =>
          have hlen0 : s.owed_len = 0#usize :=
            UScalar.eq_of_val_eq (by have := hqm.q_len; simp at this ⊢; omega)
          have hnotpos : ¬ (s.owed_len > 0#usize) := by rw [hlen0]; decide
          have hdef0 : s.deferred_mask = 0#u8 :=
            hdef_s.resolve_right (fun ⟨_, h⟩ => by rw [hlen0] at h; simp at h)
          obtain ⟨t', hloop, hcl'⟩ := choose_len_loop1_closed_or_empty hRows' n (TcpLayerStepClock.clockAt now) s hcl
          have hclen : Tcp.choose_len mem s now = ok (none, { s with rows := t', prepared := .Nothing }) := by
            simp only [TcpEffect.Tcp.choose_len_eq]
            rw [TcpLayerStepClock.clock_at_eq, bind_ok]
            have hcond_f : ((s.owed_len > 0#usize) || (s.deferred_mask != 0#u8)) = false := by
              simp [hnotpos, hdef0]
            simp only [hcond_f, Bool.false_eq_true, ↓reduceIte, hcl.1, bind_ok]
            exact hloop
          have hprep' : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
              mem s now = ok (none, { s with rows := t', prepared := .Nothing }) := by
            simp only [TcpEffect.Tcp.layer_prepare_eq]
            simp only [hclen, bind_ok, uncurry]
          have hprep0 : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
              mem s now = ok (none, s') := hprep
          rw [hprep'] at hprep0
          obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj hprep0)
          have hm0 : (0#u8 &&& DEFERRED_OWED) = 0#u8 := by rewrite [DEFERRED_OWED_eq]; decide
          have hw' : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
              mem { s with rows := t', prepared := .Nothing } = ok seq.FAR := by
            simp only [TcpEffect.Tcp.layer_wake_eq, TcpEffect.Tcp.earliest_eq]
            simp only [hnotpos, hdef0, hm0, lift, bind_ok, decide_false, Bool.false_and,
              bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hcl'.1]
            simpa [hdef0, TcpLayerHostWalks.walk] using earliest_loop_closed hRows' { s with rows := t', prepared := .Nothing }
              n hcl' n.val 0#usize (by simp)
          have hw0 : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
              mem { s with rows := t', prepared := .Nothing } = ok w := hwake
          rw [hw'] at hw0
          obtain rfl := ok_inj hw0
          exact absurd (by simp [seq.FAR_eq, core.num.U64.MAX, U64.max_eq, U64.rMax]) hne
        | cons head rest =>
          let sClk : Tcp M Bf Rn Rw Ow := if TcpLayerStepClock.clockAt now > s.clock then { s with clock := TcpLayerStepClock.clockAt now } else s
          have hsClk_owed : sClk.owed = s.owed := by dsimp [sClk]; split <;> rfl
          have hsClk_start : sClk.owed_start = s.owed_start := by dsimp [sClk]; split <;> rfl
          have hqm_clk : QueueMatch lw cap sClk (head :: rest) := hclk_qm s _ now hqm
          have hpos : s.owed_len > 0#usize := by
            have := hqm.q_len; simp at this; show (0#usize).val < s.owed_len.val; simp; omega
          have hst_lt : sClk.owed_start.val < (lw.view sClk.owed).length := by
            rw [hqm_clk.cap_eq]; exact hqm_clk.start_lt
          obtain ⟨o, ho, -⟩ := ok_of_spec (Slice.index_usize_spec (lw.view sClk.owed) sClk.owed_start hst_lt)
          have ho_s : Slice.index_usize (lw.view s.owed) s.owed_start = ok o := by
            simpa [hsClk_owed, hsClk_start] using ho
          have hmss := (hqm.head_syn_mss (by have := hqm.q_len; have h' : (0#usize).val < s.owed_len.val := hpos; simp at h'; omega) ho_s)
          obtain ⟨rq, hrq, -, -, -, -⟩ := send_of_owed_facts o
          by_cases hheld : s.deferred_mask = DEFERRED_OWED ∧ s.deferred_at = (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock) ∧ (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock).val < seq.FAR.val - 1
          · -- held: `prepare` answers nothing, the wake is `FAR - 1`, and there the head goes
            obtain ⟨hdmo, hat, hbelow⟩ := hheld
            obtain ⟨t', hprepN, hcl'⟩ := prepare_closed_held hRows' s n now hcl hpos hdmo hat hbelow
            have hprep0 : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
                mem s now = ok (none, s') := hprep
            rw [hprepN] at hprep0
            obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj hprep0)
            have hsClk_dm : sClk.deferred_mask = s.deferred_mask := by dsimp [sClk]; split <;> rfl
            have hsClk_len : sClk.owed_len = s.owed_len := by dsimp [sClk]; split <;> rfl
            let s1 : Tcp M Bf Rn Rw Ow := { sClk with rows := t', prepared := .Nothing }
            have hpos1 : s1.owed_len > 0#usize := by
              show sClk.owed_len > 0#usize; rw [hsClk_len]; exact hpos
            have hdm1 : s1.deferred_mask = DEFERRED_OWED := by
              show sClk.deferred_mask = _; rw [hsClk_dm]; exact hdmo
            have hclk1 : s1.clock = s1.deferred_at := by
              show sClk.clock = sClk.deferred_at
              dsimp only [sClk]
              by_cases hgt : TcpLayerStepClock.clockAt now > s.clock
              · simp only [hgt, ↓reduceIte] at hat ⊢; exact hat.symm
              · simp only [hgt, ↓reduceIte] at hat ⊢; exact hat.symm
            obtain ⟨w0, hw0, hw0v⟩ := wake_closed_held hRows' lw s1 n hcl' hpos1 hdm1 hclk1
            have hw1 : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake mem s1 = ok w := hwake
            rw [hw0] at hw1
            have hwv : w.val = seq.FAR.val - 1 := by rw [← ok_inj hw1]; exact hw0v
            have hF := seq.FAR_val_max
            have hF2 := seq.FAR_val
            refine ⟨by omega, ?_⟩
            have ho1 : Slice.index_usize (lw.view s1.owed) s1.owed_start = ok o := ho
            obtain ⟨t2, dm2, da2, hclen2, -, -⟩ :=
              choose_len_closed_owed hRows' lw s1 n w o hcl' hpos1 ho1 (Or.inr hdm1)
                (fun _ _ => by
                  have heff := TcpLayerStepClock.effNow_val s1 w
                  simp only [TcpLayerStepClock.effNow, callTime] at heff
                  omega) hmss
            exact ⟨_, _, prepare_of_choose_len_reset lw hclen2 rfl (by split <;> exact ho1) hrq,
              Or.inl rfl⟩
          obtain ⟨t', dm', da', hclen, -, -⟩ :=
            choose_len_closed_owed hRows' lw s n now o hcl hpos ho_s (hdef_s.imp id And.left) (fun h1 h2 => Classical.byContradiction fun hc => hheld ⟨h1, h2, Nat.lt_of_not_le hc⟩) hmss
          have hprep' : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
              mem s now = ok (some { len := owedLen o, requested := rq, least := 0#usize },
                { sClk with rows := t', deferred_mask := dm', deferred_at := da', prepared := .Reset }) := by
            simp only [TcpEffect.Tcp.layer_prepare_eq]
            change Tcp.choose_len mem s now =
              ok (some (owedLen o),
                { sClk with rows := t', deferred_mask := dm', deferred_at := da', prepared := .Reset }) at hclen
            simp only [hclen, bind_ok, uncurry, lw.as_ref, ho, hrq]
          have hprep0 : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
              mem s now = ok (none, s') := hprep
          rw [hprep'] at hprep0
          simp only [Result.ok.injEq, Prod.mk.injEq] at hprep0
          cases hprep0.1
      · -- emit strictly decreases owed_len
        intro s l h now hd s' out s'' out' ⟨q, hcl, _, hdef_s, hqm, _, _, _, _, _, _⟩ hprep hout hemit
        cases q with
        | nil =>
          have hlen0 : s.owed_len = 0#usize :=
            UScalar.eq_of_val_eq (by have := hqm.q_len; simp at this ⊢; omega)
          have hnotpos : ¬ (s.owed_len > 0#usize) := by rw [hlen0]; decide
          have hdef0 : s.deferred_mask = 0#u8 :=
            hdef_s.resolve_right (fun ⟨_, h⟩ => by rw [hlen0] at h; simp at h)
          obtain ⟨t', hloop, -⟩ := choose_len_loop1_closed_or_empty hRows' n (TcpLayerStepClock.clockAt now) s hcl
          have hprep' : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
              mem s now = ok (none, { s with rows := t', prepared := .Nothing }) := by
            simp only [TcpEffect.Tcp.layer_prepare_eq, TcpEffect.Tcp.choose_len_eq]
            have hcond_f : ((s.owed_len > 0#usize) || (s.deferred_mask != 0#u8)) = false := by
              simp [hnotpos, hdef0]
            simp only [TcpLayerStepClock.clock_at_eq, hcond_f, Bool.false_eq_true, ↓reduceIte, hcl.1, bind_ok]
            rw [hloop, bind_ok]; rfl
          have hprep0 : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
              mem s now = ok (some hd, s') := hprep
          rw [hprep'] at hprep0
          simp only [Result.ok.injEq, Prod.mk.injEq] at hprep0
          cases hprep0.1
        | cons head rest =>
          have h0_raw := hqm.entry 0 (by simp)
          obtain ⟨a, r, bs, hhead_eq, -, -, -, -⟩ := h0_raw
          simp only [List.getElem_cons_zero] at hhead_eq
          subst hhead_eq
          let sClk : Tcp M Bf Rn Rw Ow := if TcpLayerStepClock.clockAt now > s.clock then { s with clock := TcpLayerStepClock.clockAt now } else s
          have hsClk_owed : sClk.owed = s.owed := by dsimp [sClk]; split <;> rfl
          have hsClk_start : sClk.owed_start = s.owed_start := by dsimp [sClk]; split <;> rfl
          have hqm_clk : QueueMatch lw cap sClk (.reply a r bs :: rest) := hclk_qm s _ now hqm
          have hpos : s.owed_len > 0#usize := by
            have := hqm.q_len; simp at this; show (0#usize).val < s.owed_len.val; simp; omega
          have hst_lt : sClk.owed_start.val < (lw.view sClk.owed).length := by
            rw [hqm_clk.cap_eq]; exact hqm_clk.start_lt
          obtain ⟨o, ho, -⟩ := ok_of_spec (Slice.index_usize_spec (lw.view sClk.owed) sClk.owed_start hst_lt)
          have ho_s : Slice.index_usize (lw.view s.owed) s.owed_start = ok o := by
            simpa [hsClk_owed, hsClk_start] using ho
          by_cases hheld : s.deferred_mask = DEFERRED_OWED ∧ s.deferred_at = (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock) ∧ (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock).val < seq.FAR.val - 1
          · obtain ⟨t'', hprepN, -⟩ :=
              prepare_closed_held hRows' s n now hcl hpos hheld.1 hheld.2.1 hheld.2.2
            have hprep0 : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
                mem s now = ok (some hd, s') := hprep
            rw [hprepN] at hprep0
            simp only [Result.ok.injEq, Prod.mk.injEq] at hprep0
            cases hprep0.1
          obtain ⟨t', dm', da', hclen, -, -⟩ :=
            choose_len_closed_owed hRows' lw s n now o hcl hpos ho_s (hdef_s.imp id And.left) (fun h1 h2 => Classical.byContradiction fun hc => hheld ⟨h1, h2, Nat.lt_of_not_le hc⟩) (hqm.head_syn_mss (by have := hqm.q_len; have h' : (0#usize).val < s.owed_len.val := hpos; simp at h'; omega) ho_s)
          obtain ⟨rq, hrq, -, -, -, -⟩ := send_of_owed_facts o
          let s1 : Tcp M Bf Rn Rw Ow :=
            { sClk with rows := t', deferred_mask := dm', deferred_at := da', prepared := .Reset }
          have hs1_sc : Tcp.step_clock mem s1 now = ok (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock, s1) := by
            rw [TcpLayerStepClock.step_clock_ite]
            by_cases hgt : TcpLayerStepClock.clockAt now > s.clock
            · have hnot : ¬ (TcpLayerStepClock.clockAt now > TcpLayerStepClock.clockAt now) := fun h => Nat.lt_irrefl _ h
              simp [s1, sClk, hgt, hnot]
            · simp [s1, sClk, hgt]
          have hprep' : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
              mem s now = ok (some { len := owedLen o, requested := rq, least := 0#usize },
                s1) := by
            simp only [TcpEffect.Tcp.layer_prepare_eq]
            change Tcp.choose_len mem s now = ok (some (owedLen o), s1) at hclen
            simp only [hclen, bind_ok, uncurry, s1, lw.as_ref, ho, hrq]
          have hprep0 : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
              mem s now = ok (some hd, s') := hprep
          rw [hprep'] at hprep0
          obtain ⟨hhd, rfl⟩ := Prod.mk.inj (ok_inj hprep0)
          obtain rfl := Option.some.inj hhd
          have hqm1 : QueueMatch lw cap s1 (.reply a r bs :: rest) :=
            (hqm_clk.frame rfl rfl rfl)
          obtain ⟨o', s2, htake, -, -, -, -, hqm2, -, -, -⟩ := take_owed_pop_spec lw hqm1
          have ho_eq : o' = o := by
            simp only [TcpEffect.Tcp.take_owed_eq] at htake
            dsimp only [s1] at htake
            rw [lw.as_ref, bind_ok, ho, bind_ok] at htake
            obtain ⟨_, _, htake⟩ := bind_ok_inv htake
            obtain ⟨_, _, htake⟩ := bind_ok_inv htake
            simp only [lift, bind_ok] at htake
            split at htake <;> exact (Prod.mk.inj (ok_inj htake)).1.symm
          subst o'
          have hout20 : out.length = (owedLen o).val := hout
          obtain ⟨out2, hwr, -, -, -⟩ := owed_write_spec o out hout20
          have hemit' : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit
              mem s1 now out = ok ({ s2 with prepared := .Nothing }, out2) := by
            simp only [TcpEffect.Tcp.layer_emit_eq, TcpEffect.Tcp.write_chosen_eq, TcpEffect.Tcp.write_reset_eq]
            rw [hs1_sc, bind_ok]
            have hmss : o.syn_mss = 0#u16 := hqm1.head_syn_mss (by simp) (by dsimp only [s1]; exact ho)
            cases hts : o.ts_present <;>
              simp only [s1, htake, hts, hmss, bne_self_eq_false, TcpEffect.owed_wire_len_reset_eq hmss, Bool.false_eq_true, ↓reduceIte, fixed_len_add_12, owedLen,
                fictionet_proto_tcp.segment.Summary.absent, lift, bind_ok, uncurry, uncurry_apply_pair] at hwr ⊢ <;>
              (rw [hwr]; simp only [bind_ok, uncurry_apply_pair, ite_self])
          have hemit0 : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit
              mem s1 now out = ok (s'', out') := hemit
          rw [hemit'] at hemit0
          obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj hemit0)
          have hq1 := hqm.q_len
          have hq2 := hqm2.q_len
          simp only [List.length_cons] at hq1
          dsimp only
          omega
      · -- unsent strictly decreases owed_len
        intro s l h now hd s' f s'' ⟨q, hcl, _, hdef_s, hqm, _, _, _, _, _, _⟩ hprep hunsent
        cases q with
        | nil =>
          have hlen0 : s.owed_len = 0#usize :=
            UScalar.eq_of_val_eq (by have := hqm.q_len; simp at this ⊢; omega)
          have hnotpos : ¬ (s.owed_len > 0#usize) := by rw [hlen0]; decide
          have hdef0 : s.deferred_mask = 0#u8 :=
            hdef_s.resolve_right (fun ⟨_, h⟩ => by rw [hlen0] at h; simp at h)
          obtain ⟨t', hloop, -⟩ := choose_len_loop1_closed_or_empty hRows' n (TcpLayerStepClock.clockAt now) s hcl
          have hprep' : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
              mem s now = ok (none, { s with rows := t', prepared := .Nothing }) := by
            simp only [TcpEffect.Tcp.layer_prepare_eq, TcpEffect.Tcp.choose_len_eq]
            have hcond_f : ((s.owed_len > 0#usize) || (s.deferred_mask != 0#u8)) = false := by
              simp [hnotpos, hdef0]
            simp only [TcpLayerStepClock.clock_at_eq, hcond_f, Bool.false_eq_true, ↓reduceIte, hcl.1, bind_ok]
            rw [hloop, bind_ok]; rfl
          have hprep0 : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
              mem s now = ok (some hd, s') := hprep
          rw [hprep'] at hprep0
          simp only [Result.ok.injEq, Prod.mk.injEq] at hprep0
          cases hprep0.1
        | cons head rest =>
          have h0_raw := hqm.entry 0 (by simp)
          obtain ⟨a, r, bs, hhead_eq, -, -, -, -⟩ := h0_raw
          simp only [List.getElem_cons_zero] at hhead_eq
          subst hhead_eq
          let sClk : Tcp M Bf Rn Rw Ow := if TcpLayerStepClock.clockAt now > s.clock then { s with clock := TcpLayerStepClock.clockAt now } else s
          have hsClk_owed : sClk.owed = s.owed := by dsimp [sClk]; split <;> rfl
          have hsClk_start : sClk.owed_start = s.owed_start := by dsimp [sClk]; split <;> rfl
          have hqm_clk : QueueMatch lw cap sClk (.reply a r bs :: rest) := hclk_qm s _ now hqm
          have hpos : s.owed_len > 0#usize := by
            have := hqm.q_len; simp at this; show (0#usize).val < s.owed_len.val; simp; omega
          have hst_lt : sClk.owed_start.val < (lw.view sClk.owed).length := by
            rw [hqm_clk.cap_eq]; exact hqm_clk.start_lt
          obtain ⟨o, ho, -⟩ := ok_of_spec (Slice.index_usize_spec (lw.view sClk.owed) sClk.owed_start hst_lt)
          have ho_s : Slice.index_usize (lw.view s.owed) s.owed_start = ok o := by
            simpa [hsClk_owed, hsClk_start] using ho
          by_cases hheld : s.deferred_mask = DEFERRED_OWED ∧ s.deferred_at = (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock) ∧ (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock).val < seq.FAR.val - 1
          · obtain ⟨t'', hprepN, -⟩ :=
              prepare_closed_held hRows' s n now hcl hpos hheld.1 hheld.2.1 hheld.2.2
            have hprep0 : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
                mem s now = ok (some hd, s') := hprep
            rw [hprepN] at hprep0
            simp only [Result.ok.injEq, Prod.mk.injEq] at hprep0
            cases hprep0.1
          obtain ⟨t', dm', da', hclen, -, -⟩ :=
            choose_len_closed_owed hRows' lw s n now o hcl hpos ho_s (hdef_s.imp id And.left) (fun h1 h2 => Classical.byContradiction fun hc => hheld ⟨h1, h2, Nat.lt_of_not_le hc⟩) (hqm.head_syn_mss (by have := hqm.q_len; have h' : (0#usize).val < s.owed_len.val := hpos; simp at h'; omega) ho_s)
          obtain ⟨rq, hrq, -, -, -, -⟩ := send_of_owed_facts o
          let s1 : Tcp M Bf Rn Rw Ow :=
            { sClk with rows := t', deferred_mask := dm', deferred_at := da', prepared := .Reset }
          have hprep' : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
              mem s now = ok (some { len := owedLen o, requested := rq, least := 0#usize },
                s1) := by
            simp only [TcpEffect.Tcp.layer_prepare_eq]
            change Tcp.choose_len mem s now = ok (some (owedLen o), s1) at hclen
            simp only [hclen, bind_ok, uncurry, s1, lw.as_ref, ho, hrq]
          have hprep0 : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
              mem s now = ok (some hd, s') := hprep
          rw [hprep'] at hprep0
          obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj hprep0)
          have hqm1 : QueueMatch lw cap s1 (.reply a r bs :: rest) :=
            (hqm_clk.frame rfl rfl rfl)
          obtain ⟨o', s2, htake, -, -, -, -, hqm2, -, -, -⟩ := take_owed_pop_spec lw hqm1
          have hs1_sc : Tcp.step_clock mem s1 now = ok (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock, s1) := by
            rw [TcpLayerStepClock.step_clock_ite]
            by_cases hgt : TcpLayerStepClock.clockAt now > s.clock
            · have hnot : ¬ (TcpLayerStepClock.clockAt now > TcpLayerStepClock.clockAt now) := fun h => Nat.lt_irrefl _ h
              simp [s1, sClk, hgt, hnot]
            · simp [s1, sClk, hgt]
          have huns' : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent
              mem s1 now f = ok { s2 with prepared := .Nothing } := by
            change Tcp.unsent_chosen mem s1 now = _
            simp only [TcpEffect.Tcp.unsent_chosen_eq]
            rw [hs1_sc, bind_ok]
            simp [s1, htake]
          have huns0 : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent
              mem s1 now f = ok s'' := hunsent
          rw [huns'] at huns0
          obtain rfl := ok_inj huns0
          have hq1 := hqm.q_len
          have hq2 := hqm2.q_len
          simp only [List.length_cons] at hq1
          dsimp only
          omega

#print axioms tcp_meets_rfc

end TcpLayerTop
