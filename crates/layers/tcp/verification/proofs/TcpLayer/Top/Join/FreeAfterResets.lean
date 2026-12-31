import TcpLayer.Effect.Tcp.TakesArrive
import TcpLayer.Lemmas.Handshake.Specs.AsksToOpen
import TcpLayer.Lemmas.Handshake.Specs.DecodedWords
import TcpLayer.Lemmas.Handshake.SynRecv.Front
import TcpLayer.Lemmas.RowsInvPlus.Host.FreeToTick
import TcpLayer.Lemmas.RowsInvPlus.Host.ResetsBeforeAnswer
import TcpLayer.Top.Join.ResetsLead
import TcpLayer.Top.Join.ResolutionArrival

/-! # The host is free to answer a segment after the resets of its pair

A segment that opens a connection, because it asks to or because it confirms a cookie, is answered after the resets owed for
its pair went to the queue (`BeforeAnswer`). A listener that takes the segment saw to that itself, and a connection that takes
it has the pair, so no row owes a reset for it (`PairsFree`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopRowsInvPlusHost
open TcpLayerStepClock (effNow effNow_val)
open TcpLayerTopRowsInvPlusPrepare (TickDeferredReceiptPlus)

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s t : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl} {bytes : Slice U8}
  {endpoints : fictionet_interface_datagrams.DatagramEndpoints}

/-- A segment that may open no connection finds every host free whose released rows are shut. -/
theorem freeToTick_of_never (shut : OrphansShut mem s) (never : ∀ {endpoints bytes}, ¬ TcpEffect.MayOpen mem s b endpoints bytes) :
    FreeToTick mem s now b := by
  have none_ {ends} : ¬ (AsksFor b ends ∨ ConfirmsFor mem s now b ends) := fun opens => by
    match b with
    | .ProbeDue _ _ | .Upward (.Error _ _) => exact opens.elim id id
    | .Upward (.Transport protocol d) =>
      rcases opens with ⟨_, _, _, data, asks, -⟩ | ⟨_, _, _, _, _, data, decode, read, -, -, confirmed⟩
      · exact never ⟨protocol, d, rfl, rfl, data, by simp only [Tcp.may_open, asks, bind_ok, ↓reduceIte]⟩
      · exact never ⟨protocol, d, rfl, rfl, data,
          TcpLayerTopHandshakeSpecs.may_open_of_opening decode read (.inr ⟨_, confirmed⟩)⟩
  exact ⟨⟨shut, fun _ asks => (none_ (.inl asks)).elim⟩, fun _ opens => (none_ opens).elim⟩

/-- **After the resets of its pair a segment finds the host free.** -/
theorem free_after_resets (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (deferred : TickDeferredReceiptPlus (mem := mem) laws config key cookieKey deviceMtu)
    (shut : OrphansShut mem s) (free : PairsFree mem s) (may : TcpEffect.MayOpen mem s b endpoints bytes)
    (before : Tcp.resets_before_answer mem s now endpoints bytes = ok (true, t)) :
    (∃ es, TcpTopInvPlus mem laws config key cookieKey deviceMtu t (l ++ es) h) ∧ PairsFree mem t ∧
      FreeToTick mem t (effNow t now) b := by
  obtain ⟨_, d, rfl, rfl, data, may⟩ := may
  obtain ⟨_, _, rows, -⟩ := H.witness
  have kept : RowsKept mem s t fun _ => False := ArriveSteps.kept.resets_before_answer laws (RowsKept.refl s) before
  have free : PairsFree mem t := free.of_rows rows.1.unique_tcb kept.pairs
  obtain ⟨_, asks, may', asked, -, whole⟩ := TcpLayerTopHandshakeSpecs.may_open_spec mem s bytes
  cases Library.ok_inj (may.symm.trans may')
  have long := (whole rfl).1
  obtain ⟨source, destination, ports, -⟩ := TcpLayerTopHandshakeSpecs.portsOf_spec (bytes := bytes)
    (by unfold fixedHeaderLen at long; omega)
  obtain ⟨ends, named, -⟩ := TcpLayerTopDataTake.ends_of_spec (TcpEffect.endpointsNetwork d.endpoints) source destination
  obtain ⟨_, counted, -⟩ := rows.1.count_ok
  obtain ⟨_, lookup⟩ := TcpLayerFindFor.find_for_ok laws.rows s (TcpEffect.endpointsNetwork d.endpoints) source destination
    counted
  obtain ⟨_, _, es, before', step⟩ := step_resets_before_answer H deferred now d.endpoints asked long ports named lookup
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (before.symm.trans before')
  have time : effNow t now = effNow s now := UScalar.eq_of_val_eq (by rw [effNow_val, step.clock, effNow_val]; omega)
  refine ⟨⟨es, step.rel⟩, free, freeToTick step.rel (shut.of_kept kept) fun {pair} opens {i row} slot => ?_⟩
  rcases opens with ⟨_, _, _, data', asks', ports', named'⟩ |
    ⟨_, decoded, _, _, _, data', decode, read, named', look, confirmed⟩ <;> cases Library.ok_inj (data.symm.trans data')
  · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ports.symm.trans ports')
    cases Library.ok_inj (named.symm.trans named')
    exact ⟨step.gone rfl (.inl (Library.ok_inj (asked.symm.trans asks'))) slot, time ▸ step.once slot⟩
  · obtain ⟨-, ports', -⟩ := TcpLayerTopHandshakeSpecs.decoded_words decode
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ports.symm.trans ports')
    cases Library.ok_inj (named.symm.trans named')
    refine ⟨?_, time ▸ step.once slot⟩
    obtain ⟨_, _, rows, -⟩ := step.rel.witness
    obtain ⟨_, counted, -⟩ := rows.1.count_ok
    obtain ⟨_, found, some_, -⟩ := TcpLayerTopHandshakeSpecs.find_for_spec laws.rows t _ counted
      (TcpEffect.endpointsNetwork d.endpoints) decoded.fields.source_port decoded.fields.destination_port
    cases Library.ok_inj (found.symm.trans look)
    obtain ⟨other, there, matched | listens⟩ := some_ _ rfl
    · exact fun owes => free there matched.1 slot owes
        (TcpLayerTopHandshakeSynRecvFront.ends_of_matchesPeerConn matched named)
    · have ⟨_, _, _, seen⟩ := there
      exact step.gone rfl (.inr ⟨_, other, there, listens, time ▸
        TcpLayerTopHandshakeSpecs.confirms_of_cookie decode read seen listens.1.1 confirmed⟩) slot

end TcpLayerTopJoin
