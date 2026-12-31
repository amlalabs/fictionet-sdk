import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Top.Calls.Relation
import TcpLayer.Top.Join.RecordEveryReading

/-! # A name that no row holds, against its log

`name_without_row`: a name whose place holds another name, or is released, was given by no OPEN, was given up
(RFC 9293 3.10.4, 3.10.5: RELEASE, ABORT), was settled, or gave its place to a later OPEN. When its row is CLOSED or
no row has it, no reading of the log has a connection or a LISTEN of it: it is CLOSED, "no connection state at all"
(3.3.2). A released row may still run its connection to the end; `open_row_reads` says what the log has of that one. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopHandshakeArriveDispatch
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopJoin
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle} {nm : TcpName}

theorem name_without_row (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (free : ∀ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row) →
      ¬ TcpEffect.ownsName row nm.generation) :
    let events := toHostLog (project l)
    (¬ HostCalls.NameGiven (project l) (tcpNameId nm) ∨ RecordGivenUp (subLog (tcpNameId nm) events) ∨
      (∃ later, HostCalls.NameGiven (project l) later ∧ nameRow later = nm.row.val ∧ tcpNameId nm < later) ∨
      SettledBefore l (project l).length (tcpNameId nm)) ∧
    ((∀ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row) →
        row.generation = nm.generation → row.incarnation.state = .Closed) → tcpNameId nm ∈ HostForm.names events →
      ∀ cs, HostReads (tcpNamedConfigOf (config.after l).receive_bytes deviceMtu) key 0 tcpEndpointConfig events cs
          (tcpCookieTags cookieKey) → recordAt cs events (tcpNameId nm) = ⟨[], []⟩) := by
  obtain ⟨-, _, base, names, -⟩ := rel
  refine ⟨?_, fun none_ inNames ds reads => ?_⟩
  · rcases names.names (tcpNameId nm) with gone | settled | ⟨i, row, ⟨_, _, _, there⟩, same, held⟩
    · by_cases given : HostCalls.NameGiven (project l) (tcpNameId nm)
      · rcases gone given with gone | ⟨later, given', place, above⟩
        · exact .inr (.inl gone)
        · exact .inr (.inr (.inl ⟨later, given', place.trans (tcpNameId_row nm), above⟩))
      · exact .inl given
    · exact .inr (.inr (.inr settled))
    · have eq := tcpNameId_inj same
      subst eq
      exact (free row there ⟨rfl, held⟩).elim
  · obtain ⟨cs, own, rows, -⟩ := base.witness
    rw [recordAt_same_reading base.toRel own rows.rows reads inNames]
    have other {i : Usize} {row : conn.Conn Bf Rn} (slot : SlotSome mem s i row)
        (same : slotRecordId i row = tcpNameId nm) : row.incarnation.state = .Closed := by
      obtain ⟨_, _, _, there⟩ := slot
      have eq := tcpNameId_inj same
      subst eq
      exact none_ row there rfl
    rcases recordAt_of_mem_names own rows.rows inNames with
      empty | ⟨_, _, slot, same, listens_, -⟩ | ⟨_, row, slot, same, four, -⟩
    · exact empty
    · exact nomatch (other slot same).symm.trans listens_
    · change HasFourTuple row.incarnation.state at four
      rw [other slot same] at four
      exact four.elim

end TcpTop
