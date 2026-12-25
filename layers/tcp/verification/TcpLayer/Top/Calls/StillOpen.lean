import TcpLayer.Lemmas.Calls.ConnectionOfRecord
import TcpLayer.Lemmas.Calls.PastListen
import TcpLayer.Lemmas.Close.Abort.Helpers
import TcpLayer.Top.Answers.Open
import TcpLayer.Top.Calls.ActiveLog

/-! # A connection whose row is not CLOSED is open

It was opened and has not ended, and its user did not abort it. Past LISTEN the SYN of its peer has come or its own OPEN
was active: RFC 9293 3.10.1 answers an OPEN of it "connection already exists". -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerAnswers TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopJoin TcpLayerAcceptance
open fictionet_interface_streams.tcp (TcpName)
open TcpLayerTopHandshakeOpen (network_of_facts)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}
  {nm : TcpName} {row : conn.Conn Bf Rn}

theorem open_row_live (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row))
    (named : row.generation = nm.generation) (open_ : row.incarnation.state ≠ .Closed) :
    ConnectionLog config key cookieKey deviceMtu l nm fun c log =>
      connectionLive c.agreed (entries log) c.start.isReopened = true ∧
      (entries log).any Entry.abortCall = false ∧
      (row.incarnation.state ≠ .Listen → pastListenLog log = true ∧ c.pair = endsToPair row.ends) := by
  have four (past : row.incarnation.state ≠ .Listen) : HasFourTuple row.state := by
    change HasFourTuple row.incarnation.state
    cases state : row.incarnation.state <;> trivial
  refine active_connectionLog rel read named open_ fun cs inc reads now active => ?_
  have matched := active.2.2.2
  refine ⟨?_, matched.no_abort_call, fun past =>
    ⟨(Bool.or_eq_true _ _).mpr ?_, (matched.pair_eq (four past)).symm⟩⟩
  · by_cases listens : row.incarnation.state = .Listen
    · exact TcpLayerTopCloseAbort.connectionLive_of_listening _ _ _ (matched.listen_sync listens).2.1
    · exact (matched.live_sync (four listens)).1
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨inNames, holds⟩ := TcpLayerCalls.record_of_row base.toRel reads active.1 (four past)
  rw [show slotRecordId nm.row row = tcpNameId nm by unfold slotRecordId; rw [named]] at inNames holds
  refine (TcpLayerCalls.past_listen_of_tcb reads inNames (by rw [holds]; nofun) now).imp_right ?_
  exact fun ⟨_, _, _, _, member⟩ => List.any_eq_true.mpr ⟨_, member, rfl⟩

/-- The ends another row is connected between are those of a connection that is open. -/
theorem taken_live (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {at_ : Usize}
    {la ra : fictionet_core.addresses.Address} {lp rp : U16} {net : fictionet_proto_tcp.segment.Network}
    (one : network_of la ra = ok (some net)) (taken : TakenElsewhere mem s at_ ⟨net, lp, rp⟩) :
    ∃ nm, ConnectionLog config key cookieKey deviceMtu l nm fun c log =>
      connectionLive c.agreed (entries log) c.start.isReopened = true ∧
      (entries log).any Entry.abortCall = false ∧
      c.pair.localSocket = ⟨tcpToAddr la, UInt16.ofNat lp.val⟩ ∧
      c.pair.remoteSocket = ⟨tcpToAddr ra, UInt16.ofNat rp.val⟩ := by
  obtain ⟨i, row, -, slot, four, ends⟩ := taken
  change HasFourTuple row.incarnation.state at four
  refine ⟨⟨i, row.generation⟩,
    (open_row_live rel (nm := ⟨i, row.generation⟩) slot.choose_spec.2.2 rfl fun is => ?_).mono fun c _ live => ?_⟩
  · rw [is] at four; exact four
  · have pair := (live.2.2 fun is => by rw [is] at four; exact four).2
    rw [ends] at pair
    obtain ⟨here, there, -⟩ := network_of_facts lp rp one
    exact ⟨live.1, live.2.1, by rw [pair, here], by rw [pair, there]⟩

end TcpTop

#print axioms TcpTop.open_row_live
#print axioms TcpTop.taken_live
