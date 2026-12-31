import RfcFormTcpInPlace
import TcpLayer.Top.Assembly.Discharges.PhaseFourTimers

/-! # What each call but an arrival and a RECEIVE keeps of the host's invariant

`TcpTopInvPlus` is the relation `tcp_meets_rfc_strict` keeps, without the names the host gave. An arrival also
needs the released rows shut (`arrive_taken_or_left`), and a RECEIVE the names (`TcpLayerTopJoin.receive_meets`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv
open TcpLayerTopRowsInvPlus (TcpTopInvPlus)

set_option autoImplicit false

namespace TcpLayerTopAssemblyDischarges

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s chosen next : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
  {answer : Option (fictionet_core.layer.Header Rd)} {hd : fictionet_core.layer.Header Rd}

/-- **A call the host admits returns, and it logs what the form allows.** -/
theorem call_step_plus (now : U64) (q : HostQ) (admitted : tcpAdmits deviceMtu q)
    (other : ¬ TcpLayerTopJoin.IsReceive q)
    (rel : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    ∃ x s' es, inPlaceCall mem s now q = ok (x, s') ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu s' (l ++ es)
        (h ++ [.above (.call q), .up (.answer x)]) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  rcases q with ⟨c, data⟩
  cases c with
  | OpenActive row la lp ra rp =>
    exact (TcpLayerTopRowsInvPlusHost.call_open_active_plus now row la lp ra rp data admitted rel).toObl
  | OpenPassive row lp bound =>
    exact (TcpLayerTopRowsInvPlusHost.call_open_passive_plus now row lp bound data rel).toObl
  | SendWritten nm count urgent => exact (TcpLayerTopDataSend.call_send_plus now nm count urgent data rel).toObl
  | ReceiveRead nm count => exact (other ⟨nm, count, rfl⟩).elim
  | Close nm => exact (TcpLayerTopCloseCall.call_close_plus now nm data rel).toObl
  | Release nm => exact (TcpLayerTopCloseCall.call_release_plus now nm data rel).toObl
  | Abort nm => exact (TcpLayerTopCloseAbort.call_abort_plus now nm data rel).toObl
  | Status nm => exact (TcpLayerTopRowsInvPlusHost.call_status_plus now nm data rel).toObl
  | Set nm setting => exact (TcpLayerTopRowsInvPlusHost.call_set_plus now nm setting data rel).toObl

/-- `prepare` keeps the invariant. -/
theorem prepare_keeps (rel : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (prepared : (tcpTakes mem).LayerInst.prepare s now = ok (answer, chosen)) :
    ∃ es, TcpTopInvPlus mem laws config key cookieKey deviceMtu chosen (l ++ es) h := by
  obtain ⟨_, _, es, run, kept, _⟩ := phaseFourTimersPlus.prepare_step now rel
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj (prepared.symm.trans run)
  exact ⟨es, kept⟩

/-- `emit` writes the segment `prepare` chose into any `out` of its length, and keeps the invariant. -/
theorem emit_step (rel : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (prepared : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, chosen))
    (out : Slice U8) (fits : out.length = hd.len.val) :
    ∃ next out', (tcpTakes mem).LayerInst.emit chosen now out = ok (next, out') ∧
      ∃ l h, TcpTopInvPlus mem laws config key cookieKey deviceMtu next l h := by
  obtain ⟨_, _, _, run, -, -, -, some_, -⟩ := phaseFourTimersPlus.prepare_step now rel
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (prepared.symm.trans run)
  obtain ⟨-, -, -, emits, -⟩ := some_ hd rfl
  obtain ⟨next, out', _, run, -, kept, -⟩ := emits out fits
  exact ⟨next, out', run, _, _, kept⟩

/-- `unsent` takes the refusal of the segment `prepare` chose, and keeps the invariant. -/
theorem unsent_step (rel : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (prepared : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, chosen)) (why : Nr) :
    ∃ next, (tcpTakes mem).LayerInst.unsent chosen now why = ok next ∧
      ∃ l h, TcpTopInvPlus mem laws config key cookieKey deviceMtu next l h := by
  obtain ⟨_, _, _, run, -, -, -, some_, -⟩ := phaseFourTimersPlus.prepare_step now rel
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (prepared.symm.trans run)
  obtain ⟨-, -, -, -, refused, -⟩ := some_ hd rfl
  obtain ⟨next, _, run, kept, -⟩ := refused why
  exact ⟨next, run, _, _, kept⟩

/-- `deferred` puts the segment `prepare` chose off, and keeps the invariant. -/
theorem deferred_step (rel : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (prepared : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, chosen)) :
    ∃ next, (tcpTakes mem).LayerInst.deferred chosen now = ok next ∧
      ∃ l h, TcpTopInvPlus mem laws config key cookieKey deviceMtu next l h := by
  obtain ⟨_, _, _, run, -, -, -, some_, -⟩ := phaseFourTimersPlus.prepare_step now rel
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (prepared.symm.trans run)
  obtain ⟨-, -, -, -, -, next, _, run, kept, -⟩ := some_ hd rfl
  exact ⟨next, run, _, _, kept⟩

/-- A related host always answers `prepare`. -/
theorem prepare_total (now : U64) (rel : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) :
    ∃ o s', (tcpTakes mem).LayerInst.prepare s now = ok (o, s') := by
  obtain ⟨o, s', _, run, _⟩ := phaseFourTimersPlus.prepare_step now rel
  exact ⟨o, s', run⟩

/-- A related host always answers `pull`. -/
theorem pull_total (now : U64) (rel : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) :
    ∃ p s', (tcpTakes mem).pull s now = ok (p, s') := by
  obtain ⟨p, s', _, run, _⟩ := TcpLayerTopRowsInvPlusHost.pull_step_plus now rel
  exact ⟨p, s', run⟩

/-- A related host always answers `unblocked`. -/
theorem unblocked_total (rel : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) :
    ∃ s', (tcpTakes mem).LayerInst.unblocked s = ok s' :=
  (phaseFourTimersPlus.unblocked_step rel).imp fun _ => And.left

/-- A related host always answers `wake`. -/
theorem wake_total (rel : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) :
    ∃ w, (tcpTakes mem).LayerInst.wake s = ok w :=
  (phaseFourTimersPlus.wake_step rel).imp fun _ => And.left

end TcpLayerTopAssemblyDischarges
