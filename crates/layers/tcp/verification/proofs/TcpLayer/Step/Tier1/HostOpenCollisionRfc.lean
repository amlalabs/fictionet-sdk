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
import TcpLayer.Lemmas.Close.Pull
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import StorageLaws
import TcpLayer.Lemmas.Start.RowPlaces
import TcpLayer.Lemmas.Tier1.HostOpenPassiveNamed
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Arrive.CheckRetransR1R2
import TcpLayer.Effect.Conn.SetR2
import TcpLayer.Effect.Tcp.HostOpenActive
import TcpLayer.Effect.Tcp.ConnectConflicts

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

/-- RFC 9293 §3.8.3 MUST-20/21: `set_r2` configures R2 per connection (a time
limit of its own; R1 stays `R1_RETRANSMISSIONS`). A resend that the old limit
stopped at the row's clock and the new one allows is owed again; nothing else
of the row changes. -/
theorem retrans_limits_control_rfc {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (ms : U64) :
    ∃ before after : Bool,
      arrive.Conn.check_retrans_r1_r2 iR iM eR eM c c.now = ok before ∧
      arrive.Conn.check_retrans_r1_r2 iR iM eR eM { c with settings.r2_ms := ms } c.now = ok after ∧
      conn.Conn.set_r2 iR iM eR eM c ms =
        ok { c with settings.r2_ms := ms, owes := c.owes || (!before && after) } :=
  ⟨_, _, TcpEffect.check_retrans_r1_r2_eq .., TcpEffect.check_retrans_r1_r2_eq ..,
    conn.Conn.set_r2_eq ..⟩

/-! ## Gap 4: Upward asynchronous reports & urgent data -/

variable {M Bf Rn Rw Ow : Type}

/-- Combined Tier-1 Gap 4 theorem (`upward_reports_and_urgent_rfc`):
summarizes the `Takes::pull` fast path (no report owed: nothing but the clock may change, and that only while a segment
is put off), `take_report` upward delivery and clearing, `note_urgent`, `send_written_urgent` + `outgoing` URG framing,
and `icmp_error_with_quote` soft-error upward reporting against `TcpProtoSpec`. -/
theorem upward_reports_and_urgent_rfc {Message : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (now : U64)
    (c c_rep c_urg c_wr c_icmp : conn.Conn Bf Rn)
    (rep : Option conn.Report) (seg : arrive.Seg) (base up rem : U64)
    (count : Usize) (plan : output.Plan) (window : U16)
    (out : fictionet_proto_tcp.segment.Outgoing)
    (m : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool) (q : U32) (total ihl : U16)
    (pos : U64)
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
    (h_icmp : icmp.Conn.icmp_error_with_quote
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c m v6 q total ihl = ok (eff, c_icmp)) :
    (s.reports_owed = false → ∃ clock : U64,
      clock.val = (if s.deferred_mask = 0#u8 then s.clock.val else max (Machines.callTime now) s.clock.val) ∧
      Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32LeadingSendRefusalTuple.pull
        mem s now = ok (.Nothing, { s with clock := clock })) ∧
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
  refine ⟨fun quiet => ⟨TcpLayerTopClosePull.quietClock s now, ?_, by
      rw [TcpLayerTopClosePull.takes_pull_spec, quiet]; rfl⟩,
    ⟨hrep.2.1, hrep.2.2.1, hrep.2.2.2.1, hrep.2.2.2.2.1, hrep.2.2.2.2.2.1, hrep.2.2.2.2.2.2⟩,
    ⟨hurg.1, fun hlt hor => by
      have h1 := hurg.2.2 hlt hor
      exact ⟨h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2⟩⟩,
    ⟨hsnd.1.1, hsnd.1.2, hsnd.2.1, hsnd.2.2⟩, ?_⟩
  · unfold TcpLayerTopClosePull.quietClock
    split
    · rfl
    · exact TcpLayerStepClock.effNow_val s now
  intro hsoft hlo hhi
  exact icmp_soft_report_rfc
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    c c_icmp m v6 q total ihl pos eff e hv ht hc hsoft hpos ⟨hlo, hhi⟩ h_icmp

/-- `mem`, but it gives no larger table of sent packets. An OPEN asks for none, so it does the same. -/
private def still (mem : memory.Memory M Bf Rn Rw Ow) : memory.Memory M Bf Rn Rw Ow :=
  { mem with more_sent := fun rows _ => ok (none, rows) }

private theorem still_laws (mem : memory.Memory M Bf Rn Rw Ow)
    (buf : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (runs : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst)
    (rows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (owed : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst) : TcpLayerTopInv.TcpStorageLaws (still mem) :=
  ⟨buf, runs, rows, owed, fun table _ => ⟨none, table, rfl, .refl _ table⟩⟩

/-- RFC 9293 §3.9.1.1 (MUST-41, MUST-42) and RFC 793 §2.7 ("several pending
passive OPENs (recorded in TCBs) with the same local socket"). A row may have no
memory for a connection (`Tcp.has_memory`):
- over lawful storage a row has memory exactly when one of its buffers has an
  octet or its table of reported runs a place. `Tcp.refit` gives a row the sizes
  it was asked for (`TcpTop.row_places_fitted`), so the row has memory then
  unless these three are zero;
- a passive OPEN (`Tcp.host_open_passive`) on a row in CLOSED that the host
  may reuse (`Tcp.row_reusable`), over lawful storage and a well-formed owed
  ring, that has memory is accepted: it answers a name, with the next
  generation, whatever the other rows hold, rows that listen on the same port and an overlapping
  address included (which listener a segment goes to is
  `TcpLayerDispatch.find_for_lowest_listener_rfc`);
- an active OPEN (`Tcp.host_open_active`), at any device MTU `mtu`, on an
  existing row that has memory refuses with
  `ConnectionAlreadyExists`
  (`TcpProtoSpec.CallError.connectionAlreadyExists`) whenever another live
  (non-`Closed`, non-`Listen`) row holds the exact same 4-tuple `ends`;
- on a row without memory either OPEN refuses with `InsufficientResources`
  (RFC 9293 §3.10.1: "If there is no room to create a new connection,
  return "error: insufficient resources""), whatever the state of the row and
  whatever the other rows hold, and the host stays as it is. -/
theorem host_open_collision_rfc
    (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (count : Usize)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (atIdx : Usize) (port : U16) (tbound : fictionet_interface_streams.tcp.TcpBound)
    (la ra : fictionet_core.addresses.Address) (ends : conn.Ends)
    (hnet : network_of la ra = ok (some ends.network)) (now : U64)
    (rowAt : conn.Conn Bf Rn)
    (hat : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows atIdx = ok (some rowAt)) :
    (Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst →
      Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst →
      Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst →
      Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
        mem.coreconvertAsMutSelf_OwedSliceOwedInst →
      rowAt.incarnation.state = .Closed →
      Tcp.row_reusable mem s atIdx = ok true →
      (∀ places, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed = ok places →
        s.owed_start.val < places.length ∧ places.length ≤ Usize.max / 2) →
      Tcp.has_memory mem s atIdx = ok true →
      ∃ g s', Tcp.host_open_passive mem s atIdx port tbound =
          ok (.Named { row := atIdx, generation := g }, s') ∧
        g.val = s.generation.val + 1) ∧
    ((∀ j : Usize, j.val < count.val → j ≠ atIdx →
        ∃ o, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok o) →
      (∃ j : Usize, j.val < count.val ∧ j ≠ atIdx ∧
        ∃ r : conn.Conn Bf Rn,
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some r) ∧
          r.incarnation.state ≠ .Closed ∧ r.incarnation.state ≠ .Listen ∧ r.incarnation.ends = ends) →
      Tcp.connect_conflicts mem s atIdx ends = ok true ∧
      (Tcp.has_memory mem s atIdx = ok true → ∀ mtu : U32,
        Tcp.host_open_active mem s now atIdx (la, ends.local_port) (ra, ends.remote_port) mtu =
          ok (.Refused .ConnectionAlreadyExists, s)) ∧
      (TcpProtoSpec.CallError.connectionAlreadyExists =
        TcpProtoSpec.CallError.connectionAlreadyExists)) ∧
    (Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst →
      Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst →
      Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst →
      Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
        mem.coreconvertAsMutSelf_OwedSliceOwedInst →
      ∃ filled places, Tcp.has_memory mem s atIdx = ok filled ∧
        TcpProtoSpec.HostCalls.MemoryHas mem rowAt.recv_buffer.storage rowAt.send_buffer.storage rowAt.early.rows
          rowAt.sacked.rows places ∧
        (filled = true ↔ places.HasMemory)) ∧
    (Tcp.has_memory mem s atIdx = ok false →
      Tcp.host_open_passive mem s atIdx port tbound = ok (.Refused .InsufficientResources, s) ∧
      ∀ mtu : U32,
        Tcp.host_open_active mem s now atIdx (la, ends.local_port) (ra, ends.remote_port) mtu =
          ok (.Refused .InsufficientResources, s)) := by
  refine ⟨?_, ?_, fun buf runs rows owed =>
      have sizes := TcpLayerTopStart.memoryHas_placesOf (still_laws mem buf runs rows owed) rowAt
      have ⟨filled, told, whether⟩ := TcpEffect.Tcp.has_memory_some hat sizes
      ⟨filled, _, told, sizes, whether⟩,
    fun none_ => ⟨(TcpLayerHostOpenPassive.host_open_passive_effect mem s atIdx port tbound _ _).mpr (.unfilled none_),
      fun mtu => ?_⟩⟩
  · intro hBuf hRuns hRows hOwed closed reusable ring memory
    exact host_open_passive_named (still mem) (still_laws mem hBuf hRuns hRows hOwed) s atIdx port tbound rowAt memory hat closed
      reusable ring
  · intro hrows hex
    have hcc : Tcp.connect_conflicts mem s atIdx ends = ok true := by
      simp only [TcpEffect.Tcp.connect_conflicts_eq]
      rw [hcnt, bind_ok]
      obtain ⟨b, hb, hiff⟩ :=
        connect_conflicts_loop_iff mem s.rows atIdx ends count hrows count.val 0#usize (by simp)
      have hbt : b = true := by
        rw [hiff]
        obtain ⟨j, hjc, hjs, r, hr, h1, h2, h3⟩ := hex
        exact ⟨j, Nat.zero_le _, hjc, hjs, r, hr, h1, h2, h3⟩
      rw [hb, hbt]
    have hconn : Tcp.has_memory mem s atIdx = ok true → ∀ mtu : U32,
        Tcp.host_open_active mem s now atIdx (la, ends.local_port) (ra, ends.remote_port) mtu =
          ok (.Refused .ConnectionAlreadyExists, s) := by
      intro memory mtu
      simp only [TcpEffect.Tcp.host_open_active_eq]
      rw [hnet, bind_ok]
      simp only
      rw [memory, bind_ok, ite_eq_left rfl]
      rw [show Tcp.ends_in_use mem s atIdx _ = ok true by rw [Tcp.ends_in_use, hcc, bind_ok, ite_eq_left rfl],
        bind_ok]
      simp
    exact ⟨hcc, hconn, rfl⟩
  · simp only [TcpEffect.Tcp.host_open_active_eq, hnet, none_, bind_ok, Bool.false_eq_true, ↓reduceIte]

end TcpLayerTier1
