import FictionetLayerTcp
import Pool
import RttProofs
import TcpProtoSpec
import TcpSegmentRfc
import TcpProtoSpec.Endpoint
import TcpProtoSpec.Lookup
import TcpSerialEquivalence
import TcpProtoSpec.SackRecovery
import Sockets.Spec.Core
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTier1

open TcpLayerUser (connSynTimestampOffer syn_timestamp_offer_readback)

/-- Receiving a FIN at or after the active marker leaves the earlier marker
and its run table in place. -/
theorem hold_fin_keeps_earlier {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (at_ : U64)
    (pending : c.recv.next ≤ c.recv_cold.early_fin) (earlier : c.recv_cold.early_fin ≤ at_) :
    arrive.Conn.hold_fin iR iM eR eM c at_ = ok c := by
  unfold arrive.Conn.hold_fin
  change (c.incarnation.recv.next ≤ c.incarnation.recv_cold.early_fin) at pending
  change (c.incarnation.recv_cold.early_fin ≤ at_) at earlier
  simp [pending, earlier]

#print axioms hold_fin_keeps_earlier

private theorem timers_settle_eq (t : conn.Timers) :
    ∃ w : U64, conn.Timers.settle t = ok { t with wake := w } := by
  unfold conn.Timers.settle
  obtain ⟨m1, hm1, _⟩ := min64_eq t.retransmit t.persist
  obtain ⟨m2, hm2, _⟩ := min64_eq t.time_wait t.ack
  obtain ⟨m3, hm3, _⟩ := min64_eq m1 m2
  obtain ⟨m4, hm4, _⟩ := min64_eq m3 t.idle
  rw [hm1, bind_ok, hm2, bind_ok, hm3, bind_ok, hm4, bind_ok]
  exact ⟨m4, rfl⟩

/-- RFC 9293 §3.8.3 MUST-20/21: `set_r2` configures R2 per connection (a time
limit of its own; R1 stays `R1_RETRANSMISSIONS`), and `take_negative_advice`
delivers/clears pending negative advice to IP. -/
theorem retrans_limits_control_rfc {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (ms : U64) :
    conn.Conn.set_r2 iR iM eR eM c ms =
      ok { c with settings.r2_ms := ms } ∧
    conn.Conn.take_negative_advice iR iM eR eM c =
      ok (c.incarnation.retrans.negative_advice_owed,
        { c with incarnation.retrans := { c.incarnation.retrans with negative_advice_owed := false } }) :=
  ⟨rfl, rfl⟩

/-! ## Gap 4: Upward asynchronous reports & urgent data -/

variable {M Bf Rn Rw Ow : Type}

/-- Zero-cost steady-state `Takes::pull` fast path: when `reports_owed = false`,
`Takes::pull` returns `Pulled.Nothing` without scanning any rows. -/
theorem takes_pull_fast_path_rfc
    (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (now : U64)
    (h : s.reports_owed = false) :
    Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.pull
      mem s now = ok (.Nothing, s) := by
  unfold
    Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.pull
  simp [h]

/-- Combined Tier-1 Gap 4 theorem (`upward_reports_and_urgent_rfc`):
summarizes the zero-cost `Takes::pull` fast path, `take_report` upward delivery
and clearing, `note_urgent`, `send_written_urgent` + `outgoing` URG framing,
and `icmp_error` soft-error upward reporting against `TcpProtoSpec`. -/
theorem upward_reports_and_urgent_rfc {Message : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (now : U64)
    (c c_rep c_urg c_wr c_icmp : conn.Conn Bf Rn)
    (rep : Option conn.Report) (seg : arrive.Seg) (base up rem : U64)
    (count : Usize) (plan : output.Plan) (window : U16)
    (out : fictionet_proto_tcp.segment.Outgoing)
    (m : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool) (q : U32) (pos : U64)
    (eff : icmp.Effect) (e : TcpProtoSpec.IcmpError Message)
    (h_rep : conn.Conn.take_report
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok (rep, c_rep))
    (h_up : seq.lift_seq base
      (core.num.U32.wrapping_add seg.seq (UScalar.cast .U32 seg.urgent)) = ok up)
    (h_note : arrive.Conn.note_urgent
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c seg base = ok c_urg)
    (h_rem : conn.Conn.urgent_remaining
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c_urg = ok rem)
    (h_wr : user.Conn.send_written_urgent
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c count true = ok (.Ok (), c_wr))
    (h_out : output.Conn.outgoing
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c plan window = ok out)
    (hv : e.ipv6 = v6) (ht : e.type = m.kind.val) (hc : e.code = m.code.val)
    (hpos : seq.lift_seq c.incarnation.send.una q = ok pos)
    (h_icmp : icmp.Conn.icmp_error
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c m v6 q = ok (eff, c_icmp)) :
    (s.reports_owed = false →
      Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.pull
        mem s now = ok (.Nothing, s)) ∧
    ((c.reports.pending = true → c.reports.close = .Normal →
        rep = some .ClosedNormally ∧ c_rep.reports.close = .None) ∧
      (c.reports.pending = true → c.reports.close = .Aborted →
        if c.reports.r1 then
          rep = some .ExcessiveRetransmission ∧ c_rep.reports.close = .Aborted ∧
            c_rep.reports.r1 = false ∧ c_rep.reports.pending = true
        else rep = some .Aborted ∧ c_rep.reports.close = .None) ∧
      (c.reports.pending = true → c.reports.close = .Closing →
        rep = some .Closing ∧ c_rep.reports.close = .None) ∧
      (c.reports.pending = true → c.reports.close = .None → c.reports.urgent = true →
        rep = some (.Urgent c.reports.urgent_remaining) ∧ c_rep.reports.urgent = false) ∧
      (c.reports.pending = true → c.reports.close = .None → c.reports.urgent = false →
        c.reports.icmp.active = true →
        rep = some (.Icmp c.reports.icmp.ipv6 c.reports.icmp.kind c.reports.icmp.code) ∧
        c_rep.reports.icmp = conn.IcmpReport.NONE) ∧
      (c.reports.pending = true → c.reports.close = .None → c.reports.urgent = false →
        c.reports.icmp.active = false → c.reports.r1 = true →
        rep = some .ExcessiveRetransmission ∧ c_rep.reports.r1 = false)) ∧
    (c_urg.incarnation.recv.urgent.val = max c.incarnation.recv.urgent.val up.val ∧
      (c_urg.incarnation.recv_cold.consumed.val < up.val →
        (c.incarnation.recv_cold.urgent_signaled = false ∨ c.incarnation.recv.urgent.val < up.val) →
        c_urg.reports.urgent = true ∧ c_urg.reports.pending = true ∧
        c_urg.reports.urgent_remaining.val = c_urg.incarnation.recv.urgent.val - c_urg.incarnation.recv_cold.consumed.val ∧
        c_urg.reports.urgent_remaining = rem)) ∧
    (c_wr.incarnation.send_cold.urgent_active = decide (0 < c_wr.send_buffer.len.val) ∧
      c_wr.incarnation.send_cold.urgent.val =
        min (UScalar.max .U64)
          (max c.incarnation.send.una.val (min (UScalar.max .U64) (c.incarnation.send.iss.val + 1)) +
            c_wr.send_buffer.len.val) ∧
      ((c.incarnation.send_cold.urgent_active = true ∧
        (TcpProtoSpec.Flags.ofNat plan.flags.val).syn = false ∧
        c.incarnation.send.una.val ≤ plan.seq.val ∧ plan.seq.val < c.incarnation.send_cold.urgent.val) →
        (TcpProtoSpec.Flags.ofNat out.flags.val).urg = true ∧
        out.urgent.val = min (c.incarnation.send_cold.urgent.val - plan.seq.val) 65535) ∧
      ((¬ (c.incarnation.send_cold.urgent_active = true ∧
        (TcpProtoSpec.Flags.ofNat plan.flags.val).syn = false ∧
        c.incarnation.send.una.val ≤ plan.seq.val ∧ plan.seq.val < c.incarnation.send_cold.urgent.val)) →
        (TcpProtoSpec.Flags.ofNat plan.flags.val).urg = false →
        (TcpProtoSpec.Flags.ofNat out.flags.val).urg = false ∧ out.urgent = 0#u16)) ∧
    (e.soft = true → c.incarnation.send.una.val ≤ pos.val → pos.val < c.incarnation.send.max.val →
      eff = .Kept ∧
      (c.settings.reports = .On →
        c_icmp.reports.icmp = { active := true, ipv6 := v6, kind := m.kind, code := m.code } ∧
        c_icmp.reports.pending = true)) := by
  have hrep := take_report_rfc
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    c c_rep rep h_rep
  have hurg := note_urgent_rfc
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    c c_urg seg base up rem h_up h_note h_rem
  have hsnd := send_urgent_rfc
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    c c_wr count plan window out h_wr h_out
  refine ⟨fun h0 => takes_pull_fast_path_rfc mem s now h0,
    ⟨hrep.2.1, hrep.2.2.1, hrep.2.2.2.1, hrep.2.2.2.2.1, hrep.2.2.2.2.2.1, hrep.2.2.2.2.2.2⟩,
    ⟨hurg.1, fun hlt hor => by
      have h1 := hurg.2.2 hlt hor
      exact ⟨h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2⟩⟩,
    ⟨hsnd.1.1, hsnd.1.2, hsnd.2.1, hsnd.2.2⟩, ?_⟩
  intro hsoft hlo hhi
  exact icmp_soft_report_rfc
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    c c_icmp m v6 q pos eff e hv ht hc hsoft hpos ⟨hlo, hhi⟩ h_icmp

/-- RFC 9293 §3.9.1.1 (MUST-41, MUST-42, `HostOpenOk`) and RFC 793 §2.7:
- `row_listen_conflicts` returns `false` on any non-`Listen` row (so `SYN-SENT`
  and `SYN-RECEIVED` rows NEVER conflict with a passive OPEN) and returns
  `bounds_overlap row.bound bound` iff `row.incarnation.state = .Listen ∧
  row.incarnation.ends.local_port = port`.
- a passive OPEN (`Tcp.host_open_passive`) on an existing row refuses with
  `PortInUse` when `listen_conflicts = true`, and then there exists another row
  in `State.Listen` (never `SynSent`/`SynReceived`) on `port` with overlapping
  `bound`; conversely, if no other row is in `State.Listen`, `listen_conflicts`
  is `false`.
- an active OPEN (`Tcp.host_open_active`) on an existing row refuses with
  `ConnectionAlreadyExists`
  (`TcpProtoSpec.CallError.connectionAlreadyExists`) whenever another live
  (non-`Closed`, non-`Listen`) row holds the exact same 4-tuple `ends`. -/
theorem host_open_collision_rfc
    (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (count : Usize)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (atIdx : Usize) (port : U16) (tbound : fictionet_interface_streams.tcp.TcpBound)
    (bound : conn.Bound) (hbound : bound_of tbound = ok bound)
    (la ra : fictionet_core.addresses.Address) (ends : conn.Ends)
    (hnet : network_of la ra = ok (some ends.network)) (now : U64)
    (rowAt : conn.Conn Bf Rn)
    (hat : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows atIdx = ok (some rowAt)) :
    (∀ (r : conn.Conn Bf Rn),
      (r.incarnation.state ≠ .Listen → row_listen_conflicts r port bound = ok false) ∧
      (r.incarnation.state = .Listen → r.incarnation.ends.local_port = port →
        row_listen_conflicts r port bound = bounds_overlap r.bound bound)) ∧
    (Tcp.listen_conflicts mem s atIdx port bound = ok true →
      Tcp.host_open_passive mem s atIdx port tbound = ok (.Refused .PortInUse, s) ∧
      ∃ j : Usize, j.val < count.val ∧ j ≠ atIdx ∧
        ∃ r : conn.Conn Bf Rn,
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some r) ∧
          r.incarnation.state = .Listen ∧ r.incarnation.state ≠ .SynSent ∧ r.incarnation.state ≠ .SynReceived ∧
          r.incarnation.ends.local_port = port ∧ bounds_overlap r.bound bound = ok true) ∧
    ((∀ j : Usize, j.val < count.val → j ≠ atIdx →
        ∃ o, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok o ∧
          ∀ r, o = some r → r.incarnation.state ≠ .Listen) →
      Tcp.listen_conflicts mem s atIdx port bound = ok false) ∧
    ((∀ j : Usize, j.val < count.val → j ≠ atIdx →
        ∃ o, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok o) →
      (∃ j : Usize, j.val < count.val ∧ j ≠ atIdx ∧
        ∃ r : conn.Conn Bf Rn,
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some r) ∧
          r.incarnation.state ≠ .Closed ∧ r.incarnation.state ≠ .Listen ∧ r.incarnation.ends = ends) →
      Tcp.connect_conflicts mem s atIdx ends = ok true ∧
      Tcp.host_open_active mem s now atIdx la ends.local_port ra ends.remote_port =
        ok (.Refused .ConnectionAlreadyExists, s) ∧
      (TcpProtoSpec.CallError.connectionAlreadyExists =
        TcpProtoSpec.CallError.connectionAlreadyExists)) := by
  refine ⟨fun r => ⟨(row_listen_conflicts_rfc r port bound).1,
    (row_listen_conflicts_rfc r port bound).2.1⟩, ?_, ?_, ?_⟩
  · intro hconf
    have hlis : Tcp.host_open_passive mem s atIdx port tbound = ok (.Refused .PortInUse, s) := by
      unfold Tcp.host_open_passive
      rw [hbound, bind_ok, hat, bind_ok]
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
      rw [hconf, bind_ok]
      simp
    unfold Tcp.listen_conflicts at hconf
    rw [hcnt, bind_ok] at hconf
    obtain ⟨j, _, hjc, hjs, r, hr, hst, hp, hov⟩ :=
      listen_conflicts_loop_true mem s.rows atIdx port bound count count.val 0#usize
        (by simp) hconf
    simp only [conn.Conn.state, conn.Conn.ends] at hst hp
    refine ⟨hlis, j, hjc, hjs, r, hr, hst, ?_, ?_, hp, hov⟩
    · rw [hst]; intro h; cases h
    · rw [hst]; intro h; cases h
  · intro hno_lis
    unfold Tcp.listen_conflicts
    rw [hcnt, bind_ok]
    exact listen_conflicts_loop_no_listener mem s.rows atIdx port bound count hno_lis
      count.val 0#usize (by simp)
  · intro hrows hex
    have hcc : Tcp.connect_conflicts mem s atIdx ends = ok true := by
      unfold Tcp.connect_conflicts
      rw [hcnt, bind_ok]
      obtain ⟨b, hb, hiff⟩ :=
        connect_conflicts_loop_iff mem s.rows atIdx ends count hrows count.val 0#usize (by simp)
      have hbt : b = true := by
        rw [hiff]
        obtain ⟨j, hjc, hjs, r, hr, h1, h2, h3⟩ := hex
        exact ⟨j, Nat.zero_le _, hjc, hjs, r, hr, h1, h2, h3⟩
      rw [hb, hbt]
    have hconn : Tcp.host_open_active mem s now atIdx la ends.local_port ra ends.remote_port =
        ok (.Refused .ConnectionAlreadyExists, s) := by
      unfold Tcp.host_open_active
      rw [hnet, bind_ok]
      simp only
      rw [hat, bind_ok]
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
      rw [hcc, bind_ok]
      simp
    exact ⟨hcc, hconn, rfl⟩

end TcpLayerTier1
