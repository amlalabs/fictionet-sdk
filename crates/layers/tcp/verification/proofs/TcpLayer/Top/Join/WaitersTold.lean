import RfcFormTcpTimerFront
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Top.Join.RecordEveryReading
import TcpLayer.Top.Join.ResolutionActiveFailure

/-! # A failed lookup tells every open connection that waits for it

RFC 1122 4.2.4.1 and RFC 4861 7.2.2. `WaitersHeld.row` is for every reading of the log,
`WaitersHeld.told` for the one the host's invariant holds (`RowsInv`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopHandshakeArriveDispatch

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {h : List LayerEv}
  {cs : Nat → List (Inc Msg)} {nm : Nat} {token : U128}

/-- A wait that has a TCB throughout belongs to a live incarnation in the
log. The LISTEN cuts are read in the supplied reading. -/
theorem WaitersHeld.live_of_continuous (held : WaitersHeld mem s log)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s log h)
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog log) cs (tcpCookieTags cookieKey))
    {asked : Nat} {before after : List (CallsEv Msg)}
    (split : log = before ++ .resolution (.waiting asked (some nm)) :: after)
    (tail : WaitTail after nm asked)
    (continuous : ∀ mid rest, after = mid ++ rest →
      (recordAt cs (toHostLog (before ++ .resolution (.waiting asked (some nm)) :: mid)) nm).tcbs ≠ []) :
    LiveWait log nm asked := by
  obtain ⟨_, own, rows, -, -⟩ := rel.witness
  have named := held.named nm asked (by
    rw [split]
    exact List.mem_append_right _ List.mem_cons_self)
  have clean := Uniq.listenClean_every_reading (own.1 nm named) (reads.1 nm named)
    (rows.reopen_no_syn_data nm named) (rows.listen_start_clean nm named)
  have first := rel.opened.first nm
  rw [split] at reads first ⊢
  exact LiveWait.of_continuous tail
    (by simpa only [List.append_assoc, List.singleton_append] using reads)
    (by simpa only [List.append_assoc, List.singleton_append] using first) clean continuous

/-- A connection that waits by the log and is open, in any reading of it, has a row with the mark. -/
theorem WaitersHeld.row (held : WaitersHeld mem s log)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s log h)
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog log) cs (tcpCookieTags cookieKey)) (waits : LiveWait log nm token.val)
    (open_ : (recordAt cs (toHostLog log) nm).tcbs ≠ []) :
    ∃ i row, SlotSome mem s i row ∧ slotRecordId i row = nm ∧ HasFourTuple row.state ∧
      row.incarnation.wait_v6 = token := by
  obtain ⟨own, ownReads, rows, -, -⟩ := rel.witness
  have named := held.named nm _ waits.last.logged
  rw [recordAt_same_reading rel ownReads rows reads named] at open_
  rcases recordAt_of_mem_names ownReads rows named with
    none_ | ⟨_, _, _, _, _, listens⟩ | ⟨i, row, slot, rfl, four, _⟩
  · rw [none_] at open_; exact (open_ rfl).elim
  · rw [listens] at open_; exact (open_ rfl).elim
  · have live : row.incarnation.state ≠ .Closed := fun over => by
      change HasFourTuple row.incarnation.state at four
      rw [over] at four; exact four
    exact ⟨i, row, slot, rfl, four, UScalar.eq_of_val_eq (held.marked i row _ slot live waits)⟩

/-- It is told of the failure, if its reports are on. -/
theorem WaitersHeld.told (held : WaitersHeld mem s log)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s log h)
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog log) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs log) {names : List Nat}
    (told : ToldFrom mem s token names) (waits : LiveWait log nm token.val)
    (open_ : (recordAt cs (toHostLog log) nm).tcbs ≠ []) {last : Inc Msg} (is : (cs nm).getLast? = some last)
    (on : reportsOn tcpEndpointConfig (entries last.log) = true) : nm ∈ names := by
  obtain ⟨i, row, slot, rfl, four, mark⟩ := held.row rel reads waits open_
  refine (told _).mpr ⟨i, row, slot, rfl, mark, ?_⟩
  obtain ⟨_, is', matched, _⟩ := slot_tcb_inc rows slot four
  obtain rfl := Option.some.inj (is.symm.trans is')
  have setting := matched.settings_sync.2.2.2.2.2.2.1
  cases reports : row.settings.reports with
  | On => rfl
  | Off => rw [reports, on] at setting; cases setting

end TcpLayerTopJoin
