import TcpLayer.Lemmas.Calls.ConnectionOfRecord
import TcpLayer.Lemmas.Calls.PastListen
import TcpLayer.Lemmas.Handshake.Open.Helpers
import TcpLayer.Lemmas.Handshake.Open.OwedPair
import TcpLayer.Top.Answers.OpenCall
import TcpLayer.Top.Calls.Relation

/-! # When an active OPEN is refused with "connection already exists"

RFC 9293 3.10.1 has the error for an OPEN on a connection past LISTEN. The host gives it for three causes, and
looks for them in this order: another place has a connection between the same four ends
(`Tcp::connect_conflicts`), a SYN,ACK with a cookie between them waits to leave (`Tcp::cookie_waits`), or the place
asked for has a connection itself, whatever its ends (`Conn::open_active_refusal`). The last does not ask whether the
application still holds the name of that connection: after a RELEASE the place is taken until the connection is over. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerAnswers TcpLayerStepClock
open TcpLayerTopHandshakeOpen TcpLayerTopHandshakeArriveDispatch TcpLayerCalls
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s s' : Tcp M Bf Rn Rw Ow} {log : List TcpSettleEv} {h : List LayerEvSettle}

/-- The connection is past LISTEN: the peer's SYN has come, or the user asked for the connection itself. -/
def PastListen (log : List (Ev Msg)) : Prop :=
  (peerSyn (proj (entries log))).isSome = true ∨
    ∃ t la b r, Entry.user t (.openActive la b r) ∈ entries log

/-- After the log `l`, read as `cs`, the name `nm` has a connection between `ends` that is not over and is
past LISTEN. -/
structure Connected (l : List (CallsEv Msg)) (cs : Nat → List (Inc Msg)) (nm : Nat)
    (ends : Lookup.Pair Address) : Prop where
  held : ends ∈ (recordAt cs (toHostLog l) nm).tcbs
  now : ∃ c log, current (cs nm) (subLog nm (toHostLog l)).length = some (c, log) ∧ c.pair = ends ∧
    ended (proj (entries log)) = false ∧ PastListen log

/-- `who` is the name its place has now: the row has its generation, an OPEN gave it, and none gave the
place a later one. -/
structure CurrentName (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg))
    (who : TcpName) : Prop where
  has : ∃ row, SlotSome mem s who.row row ∧ row.generation = who.generation
  given : NameGiven l (tcpNameId who)
  latest : ∀ later, NameGiven l later → nameRow later = who.row.val → later ≤ tcpNameId who

/-- Why an active OPEN of `place` between `ends` is refused with "connection already exists". -/
inductive ExistsAlready (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg))
    (cs : Nat → List (Inc Msg)) (place : Usize) (ends : Lookup.Pair Address) : Prop
  /-- Another place has a connection between the same four ends (`Tcp::connect_conflicts`). -/
  | elsewhere {who : TcpName} (other : who.row ≠ place) (current : CurrentName mem s l who)
      (connected : Connected l cs (tcpNameId who) ends)
  /-- A SYN,ACK with a cookie between the same four ends has not left yet (`Tcp::cookie_waits`). -/
  | cookie (waits : ∃ owed, owedState l = some owed ∧ ∃ r ∈ owed.replies, r.syn = true ∧ r.pair = ends)
  /-- The place has a connection, and the application did not give its name up
  (`Conn::open_active_refusal`, on a row not released). -/
  | held {who : TcpName} {has : Lookup.Pair Address} (here : who.row = place)
      (current : CurrentName mem s l who)
      (kept : ¬ RecordGivenUp (subLog (tcpNameId who) (toHostLog l)))
      (connected : Connected l cs (tcpNameId who) has)
  /-- The place has a connection the application released, so it holds no name of it, and that connection is
  not over (`Conn::open_active_refusal`, on a released row). -/
  | released {who : TcpName} {has : Lookup.Pair Address} (here : who.row = place)
      (current : CurrentName mem s l who) (gone : NameReleased l (tcpNameId who))
      (givenUp : RecordGivenUp (subLog (tcpNameId who) (toHostLog l)))
      (connected : Connected l cs (tcpNameId who) has)

/-- In every reading of the log, "connection already exists" has one of these causes. -/
theorem open_already_exists (rel : TcpRel mem laws config key cookieKey deviceMtu s log h) {now : U64}
    {place : Usize} {la ra : fictionet_core.addresses.Address} {lp rp : U16}
    (run : Tcp.host_call mem s now (.OpenActive place la lp ra rp) =
      ok (.Refused .ConnectionAlreadyExists, s'))
    {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpNamedConfigOf (config.after log).receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project log)) cs (tcpCookieTags cookieKey)) :
    ExistsAlready mem s (project log) cs place
      ⟨⟨tcpToAddr la, UInt16.ofNat lp.val⟩, ⟨tcpToAddr ra, UInt16.ofNat rp.val⟩⟩ := by
  obtain ⟨-, _, base, names, -⟩ := rel
  have base := base.toRel
  obtain ⟨_, _, rows, -⟩ := base.witness
  obtain ⟨_, count, -⟩ := rows.count_ok
  -- The connection of a row past LISTEN, and the name the row has.
  have connection {i : Usize} {row : conn.Conn Bf Rn} (slot : SlotSome mem s i row)
      (four : HasFourTuple row.state) :
      CurrentName mem s (project log) ⟨i, row.generation⟩ ∧ row.generation ≠ 0#u64 ∧
        Connected (project log) cs (slotRecordId i row) (endsToPair row.ends) := by
    obtain ⟨_, -, -, positive⟩ := slot_tcb_inc rows slot four
    have numbered : row.generation ≠ 0#u64 := fun zero => by rw [zero] at positive; cases positive
    obtain ⟨named, holds⟩ := record_of_row base reads slot four
    have inside : endsToPair row.ends ∈ (recordAt cs (toHostLog (project log)) (slotRecordId i row)).tcbs := by
      rw [holds]; exact List.mem_singleton_self _
    obtain ⟨c, l, at_, open_, pair, -⟩ := connection_of_pair inside
    exact ⟨⟨⟨row, slot, rfl⟩, names.numbered i row slot numbered, (names.rows i row slot).latest numbered⟩, numbered, inside,
      c, l, at_, pair, open_, past_listen_of_tcb reads named (List.ne_nil_of_mem inside) at_⟩
  have said := (call_open_active_says base run).1
  generalize answered : fictionet_interface_streams.tcp.TcpHostAnswer.Refused .ConnectionAlreadyExists = answer at said
  cases said with
  | taken one elsewhere =>
    obtain ⟨i, row, other, slot, four, same⟩ := elsewhere
    obtain ⟨current, -, connected⟩ := connection slot four
    have facts := network_of_facts lp rp one
    refine .elsewhere (who := ⟨i, row.generation⟩) other current ?_
    rw [same] at connected
    exact (congrArg₂ Lookup.Pair.mk facts.1 facts.2.1 : endsToPair _ = _) ▸ connected
  | cookie one queued =>
    have facts := network_of_facts lp rp one
    exact .cookie ((congrArg₂ Lookup.Pair.mk facts.1 facts.2.1 : endsToPair _ = _) ▸
      (cookieFor_iff_queued reads base.host_queue.owed_match _).mp queued)
  | @refused net row e _ one read refusal error =>
    have four : HasFourTuple row.state := by
      cases answered
      rw [TcpEffect.tcp_error_of_eq] at error
      change HasFourTuple row.incarnation.state
      unfold TcpEffect.openActiveRefusal at refusal
      cases state : row.incarnation.state <;> rw [state] at refusal <;> dsimp only at refusal
      case Closed | Listen =>
        split at refusal
        · cases refusal; cases Library.ok_inj error
        · split at refusal <;> cases refusal
          cases Library.ok_inj error
      all_goals trivial
    have slot := slotSome_of_read laws ⟨_, count⟩ read
    obtain ⟨current, numbered, connected⟩ := connection slot four
    have ours := names.rows place row slot
    cases owned : row.orphaned with
    | false =>
      refine .held (who := ⟨place, row.generation⟩) rfl current (fun gone => ?_) connected
      have closed := (ours.kept numbered owned gone).1
      change HasFourTuple row.incarnation.state at four
      rw [closed] at four
      exact four
    | true =>
      have gone := ours.released.mp owned
      have ⟨_, inside, _, is⟩ := gone
      exact .released (who := ⟨place, row.generation⟩) rfl current gone
        (given_up_of_release reads (mem_names_of_nameGiven current.given) (base.opened.first _) inside is) connected
  | _ => cases answered

end TcpTop
