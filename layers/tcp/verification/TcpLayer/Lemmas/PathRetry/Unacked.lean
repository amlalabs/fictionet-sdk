import TcpLayer.Inv.PathRetry.RowRetry
import TcpLayer.Inv.TopInv.RowDefs.PlanningFlightWf
import TcpLayer.Lemmas.Data.AgreedIndep
import TcpLayer.Inv.TopInv.RowDefs.RowMatchesInc
import TcpProtoSpec.ZeroWindow

/-! # The path retry of a row whose SYN is not acknowledged

Before our SYN is acknowledged (SYN-SENT, SYN-RECEIVED with no text sent)
SND.UNA is the ISS and SND.MAX is at most ISS + 1. The flight table then
holds no group (every stored group starts past the ISS and ends at or below
SND.MAX, `FlightWf.groups_past_iss` and `groups_wf`), no retry is armed (an
armed retry has SND.UNA past the ISS, `FlightWf.retry_after_syn`), and so no
pending mark is set (`RowPathRetry.marked`): `RowPathRetry.bare_of_unacked`.

A table with no group, no retry and no mark meets `RowPathRetry` against any
log whose positions from SND.UNA to SND.MAX are outstanding, when no sent
FIN at or past SND.UNA has a stored packet length: `RowPathRetry.of_bare`.
This carries the retry over the handshake steps that change the agreed
parameters (the send MSS): `RowRetry.of_unacked`.

`Flight::assert_host_invariant` and `Tcp::assert_flights` check the table
clauses these read on every native step (`cargo test -p fictionet-layer-tcp
--lib`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopHandshakeIcmpSpecs (FlightAtWireCut)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerPathRetry

/-- Whether a position is outstanding does not read the agreed parameters. -/
theorem outstanding_agreed (a b : Agreed) (p : List Event) (y : UInt32) :
    TcpProtoSpec.outstanding (sndState a p) y = TcpProtoSpec.outstanding (sndState b p) y := by
  obtain ⟨iss, nxt, una, -⟩ := TcpLayerTopDataAgreedIndep.sndState_core_agreed_indep a b p
  unfold TcpProtoSpec.outstanding
  rw [iss, nxt, una]

/-- A received segment without ACK moves none of ISS, SND.UNA and SND.NXT
(RFC 9293 section 3.10.7.3: only a segment with ACK moves SND.UNA), so it
keeps which positions are outstanding. -/
theorem outstanding_snoc_received_noAck (a : Agreed) (p : List Event) (x : Rx)
    (noAck : x.seg.header.flags.ack = false) (y : UInt32) :
    TcpProtoSpec.outstanding (sndState a (p ++ [.received x])) y =
      TcpProtoSpec.outstanding (sndState a p) y := by
  rw [TcpProtoSpec.ZeroWindow.sndState_append]
  unfold sndStep
  simp only [noAck, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  split <;> rfl

/-- A received segment that is not processed changes no send variable
(`sndStep` reads only processed arrivals). -/
theorem outstanding_snoc_received_nonProcess (a : Agreed) (p : List Event) (x : Rx)
    (unprocessed : x.d.action ≠ .process) (y : UInt32) :
    TcpProtoSpec.outstanding (sndState a (p ++ [.received x])) y =
      TcpProtoSpec.outstanding (sndState a p) y := by
  rw [TcpProtoSpec.ZeroWindow.sndState_append]
  unfold sndStep
  simp only [beq_false_of_ne unprocessed, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- A row whose record has no FIN of ours has no sent FIN. -/
theorem fin_unsent_of_ourFinSeq_none {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc) (four : HasFourTuple row.state)
    (none : ourFinSeq inc.proto = none) :
    ∀ at' : U64, row.incarnation.send.fin ≠ conn.Fin.Sent at' := by
  intro at' sent
  have recorded := (matched.fin_sent_iff four).1 at' sent
  rw [none] at recorded
  cases recorded

section Table

variable {B E Message : Type}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- A table with no group, no retry and no pending mark, against a log whose
positions from SND.UNA to SND.MAX are outstanding, with no stored packet
length for a sent FIN at or past SND.UNA. -/
theorem RowPathRetry.of_bare {law : PoolProofs.Lawful eR eM} {row : conn.Conn B E}
    {agreed : Agreed} {tr : List (Entry Message)}
    (empty : row.flight.len.val = 0) (idle : row.flight.retry_end = 0#u64)
    (whole : row.flight.pending_packet_end = 0#u64)
    (fin : ∀ at_ : U64, row.incarnation.send.fin = .Sent at_ → row.send.una ≤ at_ →
      row.flight.fin_packet_len = 0#u64)
    (outstanding : ∀ pos : Nat, row.send.una.val ≤ pos → pos < row.send.max.val →
      TcpProtoSpec.outstanding (sndState agreed (proj tr)) (UInt32.ofNat pos) = true) :
    RowPathRetry law row agreed tr :=
  RowPathRetry.of_idle
    ⟨outstanding, fun i _ indexed => by omega,
      fun at_ sent low stored => (stored (fin at_ sent low)).elim⟩
    idle whole

/-- Before our SYN is acknowledged (SND.UNA not past the ISS, SND.MAX at most
ISS + 1) the table holds no group, no retry and no pending mark. -/
theorem RowPathRetry.bare_of_unacked {law : PoolProofs.Lawful eR eM} {row : conn.Conn B E}
    {agreed : Agreed} {tr : List (Entry Message)} {queued : Usize}
    (retry : RowPathRetry law row agreed tr)
    (wf : FlightSlotWf law row.flight row.send.iss row.send.una row.send.max queued)
    (unacked : row.send.una.val ≤ row.send.iss.val)
    (unsynced : row.send.max.val ≤ row.send.iss.val + 1) :
    row.flight.len.val = 0 ∧ row.flight.retry_end = 0#u64 ∧
      row.flight.pending_packet_end = 0#u64 := by
  have empty : row.flight.len.val = 0 := by
    by_contra stored
    have first := wf.bounds.groups_wf 0 (by omega)
    have past := wf.bounds.groups_past_iss 0 (by omega)
    obtain ⟨-, -, ordered, -, below, -⟩ := first
    omega
  have idle : row.flight.retry_end = 0#u64 := by
    apply UScalar.eq_of_val_eq
    by_contra armed
    have synced := wf.bounds.retry_after_syn (by simpa using armed)
    omega
  have whole : row.flight.pending_packet_end = 0#u64 := by
    by_contra marked
    exact (retry.marked marked) idle
  exact ⟨empty, idle, whole⟩

end Table

variable {Bf Rn : Type}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwE : PoolProofs.Lawful eR eM}

/-- The retry over a step taken before our SYN is acknowledged, which may
change the agreed parameters: the old row's SND.UNA is not past the ISS and
its SND.MAX is at most ISS + 1, the new row keeps the table, the new log has
the new row's positions from SND.UNA to SND.MAX outstanding (given that the
old log has the old row's), and no stored packet length is read for a sent
FIN at or past SND.UNA. -/
theorem RowRetry.of_unacked {row row' : conn.Conn Bf Rn} {init : List (Inc Msg)}
    {inc inc' : Inc Msg}
    (wf : FlightSlotWf lwE row.flight row.send.iss row.send.una row.send.max
      row.send_buffer.len)
    (four : HasFourTuple row.state)
    (unacked : row.send.una.val ≤ row.send.iss.val)
    (unsynced : row.send.max.val ≤ row.send.iss.val + 1)
    (tracked : row'.flight = row.flight)
    (fin : HasFourTuple row'.state → ∀ at_ : U64, row'.incarnation.send.fin = .Sent at_ →
      row'.send.una ≤ at_ → row.flight.fin_packet_len = 0#u64)
    (outstanding : HasFourTuple row'.state →
      (∀ pos : Nat, row.send.una.val ≤ pos → pos < row.send.max.val →
        TcpProtoSpec.outstanding (sndState inc.agreed (proj (entries inc.log)))
          (UInt32.ofNat pos) = true) →
      ∀ pos : Nat, row'.send.una.val ≤ pos → pos < row'.send.max.val →
        TcpProtoSpec.outstanding (sndState inc'.agreed (proj (entries inc'.log)))
          (UInt32.ofNat pos) = true) :
    RowRetry lwE row (init ++ [inc]) → RowRetry lwE row' (init ++ [inc']) := by
  intro retry
  obtain ⟨empty, idle, whole⟩ :=
    (retry.last four).bare_of_unacked wf unacked unsynced
  refine RowRetry.snoc fun four' => RowPathRetry.of_bare ?_ ?_ ?_ ?_
    (outstanding four' (retry.last four).history.outstanding)
  · rw [tracked]; exact empty
  · rw [tracked]; exact idle
  · rw [tracked]; exact whole
  · intro at_ sent low
    rw [tracked]
    exact fin four' at_ sent low

end TcpLayerPathRetry
