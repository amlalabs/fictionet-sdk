import LayerTcpAcceptance.Settlement

/-! # What `Tcp::settle` and `Tcp::refit` must answer

`net` asks `Tcp::settle` whether the place of a closed connection is over, before it gives the place
to another one, and `Tcp::refit` when it also puts other memory in the place. RFC 9293 has no such
calls. What it fixes is what must not be lost by them: a connection leaves the host only by one of its
own ends (3.10.4, 3.10.5, 3.10.7, 3.10.8), its user is told of that end (3.6, MUST-12), and an aborted
connection sends its reset (3.10.5).

`SettleAnswers takes settle refit` is the release theorem's statement (`ReleaseWith`) with these rules on
the settlements `settle` and `refit`, each in every state the calls reach and under every reading of its log:

* `true` exactly when no `Unsettled` cause holds, or memory came for a place that waits (`PlaceWaits`), and the buffers
  that came are not too long (`BuffersFit`), so `false` is an answer only with a cause;
* `false` changes nothing;
* after `true` for a place that was over, a call on a name of the place is answered "connection does not exist". A place
  that waits has no name of the program's any more: it released the connection;
* no connection of the log is ended by a request for resources (`NothingReclaimed`): this host has no
  call that makes one, and with the event allowed a log could end a connection nothing ended;
* each connection of the log was given by an OPEN (`AllOpened`): with others allowed, a log could say that a
  place still has the memory of a connection no call opened, when `refit` answered `true` for other memory.

The relation is one for all functions `memoryOf`, so each call may bring memory of its own (`MemoryOfEachCall.lean`).

`SettledGone`, `NothingReclaimed` and `AllOpened` are rules about our own call and our own host, not RFC 9293's; they
stand beside `tcpForm` in `settleForm`.

`SettleAnswers tcpTakes Tcp.settle Tcp.refit` is what must be proved. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpTop

set_option autoImplicit false

namespace TcpLayerAcceptance

/-! ## The place, as the log tells it -/

/-- A connection of the place `slot` is not CLOSED (RFC 9293 3.10.4: "i.e., TCB does not exist"): one
of its names holds a TCB or is in LISTEN. -/
def PlaceOpen (cs : Nat → List (Inc Msg)) (l : List TcpSettleEv) (slot : Nat) : Prop :=
  ∃ nm ∈ names (toHostLog (project l)), nameRow nm = slot ∧
    recordAt cs (toHostLog (project l)) nm ≠ ⟨[], []⟩

/-- A report to the user of a connection of the place is not pulled yet. -/
def ReportWaits (l : List TcpSettleEv) (slot : Nat) : Prop :=
  ∃ reports, pendingReports (project l) = some reports ∧ ∃ r ∈ reports, nameRow r.1 = slot

/-- The place owes the reset of an aborted connection, and the host's `ring` places for resets are
all taken. -/
def ResetStuck (ring : Nat) (l : List TcpSettleEv) (slot : Nat) : Prop :=
  ∃ owed, owedState (project l) = some owed ∧ (∃ r ∈ owed.aborts, nameRow r.1 = slot) ∧
    ring ≤ owed.replies.length

/-- Why the place `slot` is not over; `filled` says whether the place holds a row. -/
inductive Unsettled (cs : Nat → List (Inc Msg)) (filled : Bool) (ring : Nat) (l : List TcpSettleEv)
    (slot : Nat) : Prop where
  | noRow (empty : filled = false)
  | open_ (still : PlaceOpen cs l slot)
  | report (waits : ReportWaits l slot)
  | reset (stuck : ResetStuck ring l slot)

/-- The place is not over and needs no memory: its connection is in TIME-WAIT, where "The only thing that can arrive in
this state is a retransmission of the remote FIN" (RFC 9293 3.10.7.4), and the program released it, so it reads no octet
more. -/
def PlaceWaits (cs : Nat → List (Inc Msg)) (l : List TcpSettleEv) (slot : Nat) : Prop :=
  ∃ nm ∈ names (toHostLog (project l)), nameRow nm = slot ∧
    ∃ c log, current (cs nm) (subLog nm (toHostLog (project l))).length = some (c, log) ∧
      ended (proj (entries log)) = false ∧ timeWait c.agreed (proj (entries log)) = true ∧ releasedIn log = true

/-- Neither buffer that came with a settlement is longer than half the address space. -/
def BuffersFit : Option RowPlaces → Prop
  | none => True
  | some sizes => sizes.receive_bytes.val ≤ Usize.max / 2 ∧ sizes.send_bytes.val ≤ Usize.max / 2

/-- After a settlement answered `true`, every call on a name of its place is answered "connection
does not exist" (RFC 9293 3.10.2 to 3.10.6, CLOSED STATE). -/
def SettledGone (l : List TcpSettleEv) : Prop :=
  ∀ before e after, l = before ++ .base e :: after →
    ∀ nm ask answer, SettledBefore before (project before).length nm →
      .call nm ask ∈ e.above → .user nm answer ∈ e.up → answer = .refused .connectionDoesNotExist

/-- No connection ends because a resource manager asked for it (`Entry.reclaimed`, RFC 6429 1). -/
def NothingReclaimed (l : List TcpSettleEv) : Prop :=
  ∀ nm x t, .conn nm x ∈ toHostLog (project l) → x.ev ≠ .entry (.reclaimed t)

/-- An OPEN returned the name of each connection of the log, or the application gave the connection up. -/
def AllOpened (l : List TcpSettleEv) : Prop :=
  ∀ nm ∈ names (toHostLog (project l)),
    NameGiven (project l) nm ∨ RecordGivenUp (subLog nm (toHostLog (project l)))

/-- `tcpForm` over logs in which `NothingReclaimed`, `SettledGone` and `AllOpened` hold. -/
noncomputable def settleForm (config : TcpHostConfig) (key : Std.Array U8 32#usize)
    (cookieKey : Option TcpCookieKey) (deviceMtu : U32) :=
  let base := tcpForm config key cookieKey deviceMtu
  { base with Allowed := fun l => base.Allowed l ∧ NothingReclaimed l ∧ SettledGone l ∧ AllOpened l }

/-- The log `l` of a host started from `c`, read as the connection logs `cs`. -/
def Reads {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow) (c : TcpInit M Bf Rn Rw Ow)
    (l : List TcpSettleEv) (cs : Nat → List (Inc Msg)) : Prop :=
  HostReads (tcpNamedConfigOf ((c.host mem).after l).receive_bytes c.deviceMtu.val) c.key 0 tcpEndpointConfig
    (toHostLog (project l)) cs (c.cookieKey.map TcpLayerCookieTag.keyTag)

/-! ## The statement -/

/-- What the head of this file says of a settlement of the place `slot` in the state `s` after the log `l`, which
answered `did` and left `s'`. `sizes` is the size of the memory that came with it, if any. -/
def SettlementAnswer {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow) (c : TcpInit M Bf Rn Rw Ow)
    (s : Tcp M Bf Rn Rw Ow) (l : List TcpSettleEv) (slot : Usize) (sizes : Option RowPlaces) (did : Bool)
    (s' : Tcp M Bf Rn Rw Ow) : Prop :=
  (did = false → s' = s) ∧
    ∀ row ring, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows slot = ok row →
      mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed = ok ring → ∀ cs, Reads mem c l cs →
        (did = true ↔ (¬ Unsettled cs row.isSome ring.val.length l slot.val ∨ sizes.isSome ∧ PlaceWaits cs l slot.val) ∧
          BuffersFit sizes)

/-- The layer `takes` with the settlements `settle` and `refit` meets RFC 9293, and both
answer as the head of this file says, `refit` with any memory. -/
def SettleAnswers
    (takes : ∀ {M Bf Rn Rw Ow : Type}, memory.Memory M Bf Rn Rw Ow →
      fictionet_core.layer.Takes (Tcp M Bf Rn Rw Ow) Bl Ab Rf Ur fictionet_core.layer.NoUnit Rd Nr Unit)
    (settle : Settle) (refit : Refit) : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow) (_ : TcpStorageLaws mem)
    (_ : Counts mem),
    ∃ Rel : TcpInit M Bf Rn Rw Ow → Tcp M Bf Rn Rw Ow → List TcpSettleEv → List LayerEvSettle → Prop,
      Starts (startTcp mem) Rel ∧
      ∀ memoryOf c, MeetsRfc (takes mem) (settlesBy mem memoryOf c.deviceMtu.val settle refit)
          (settleForm (c.host mem) c.key c.cookieKey c.deviceMtu.val) tcpReadingWithSettle
          TcpProtoSpec.maxIpPayload tcpBack (fun _ _ => True) (Rel c)
          (arrivalEvidence := some (tcpArrivalEvidence c.deviceMtu.val)) ∧
        ∀ s l h, Rel c s l h → ∀ slot did s',
          (settle mem s slot = ok (did, s') → SettlementAnswer mem c s l slot none did s') ∧
          ∀ replacement sizes,
            MemoryHas mem replacement.receive replacement.send replacement.early replacement.scoreboard sizes →
            refit mem s slot replacement = ok (did, s') → SettlementAnswer mem c s l slot (some sizes) did s'

section

variable {M Bf Rn Rw Ow : Type}

/-- What crosses at a `Tcp::refit` of the place `at_` with memory of the size `sizes`, answered `did`. -/
abbrev refitCrosses (at_ : Usize) (sizes : RowPlaces) (did : Bool) : List LayerEvSettle :=
  [.above (.call (.inr (.inl (at_, some sizes)))), .up (.answer (.inr (.inl did)))]

/-- `Tcp::refit` with `replacement` returns, by events RFC 9293 allows, and answers as `SettleAnswers` says. -/
def RefitAnswers (mem : memory.Memory M Bf Rn Rw Ow) (c : TcpInit M Bf Rn Rw Ow)
    (Rel : Tcp M Bf Rn Rw Ow → List TcpSettleEv → List LayerEvSettle → Prop) (replacement : memory.RowMemory Bf Rn) : Prop :=
  ∀ {s l h}, Rel s l h → ∀ (at_ : Usize) (sizes : RowPlaces),
    MemoryHas mem replacement.receive replacement.send replacement.early replacement.scoreboard sizes →
    ∃ did s' es, Tcp.refit mem s at_ replacement = ok (did, s') ∧
      Rel s' (l ++ es) (h ++ refitCrosses at_ sizes did) ∧ SettlementAnswer mem c s l at_ (some sizes) did s'

end

end TcpLayerAcceptance
