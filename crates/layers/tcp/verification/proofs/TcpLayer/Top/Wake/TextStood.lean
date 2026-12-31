import LayerRfc.Restrict
import TcpLayer.Top.Join.Learned
import TcpLayer.Top.Wake.TextArrive
import TcpLayer.Top.Wake.TextDeferred
import TcpLayer.Top.Wake.TextEmit
import TcpLayer.Top.Wake.TextHostCall
import TcpLayer.Top.Wake.TextPrepare
import TcpLayer.Top.Wake.TextQuiet
import TcpLayer.Top.Wake.TextTimed
import TcpLayer.Top.Wake.TextTimedCall

/-! # Text that waited through a run of calls

`TextStood start l₀ s l`: the host went from `start` at the log `l₀` to `s` at the log `l`. Text that waited all along
still counts its wait from where it did at `start`, and what TCP says of waits while its mark is off (`TextTimed`) goes
on. Every call of the layer and of its API keeps this (`text_stood_keeps`), so it stands beside the relation of the host
in a composition of layers. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {memoryOf : RowPlaces → Option (memory.RowMemory Bf Rn)} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {start s s' : Tcp M Bf Rn Rw Ow} {l₀ l es : List TcpSettleEv} {h : List LayerEvSettle} {nm since : Nat}

/-- From `start` at the log `l₀` to `s` at the log `l`, text that waited all along counts its wait as before, and
`TextTimed` goes on. A call that changes the host adds to its log after it, so this speaks of every log that goes on
from `l` and is the host's. -/
def TextStood (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem) (config : TcpHostConfig)
    (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : U32) (start : Tcp M Bf Rn Rw Ow)
    (l₀ : List TcpSettleEv) (s : Tcp M Bf Rn Rw Ow) (l : List TcpSettleEv) : Prop :=
  ∃ ran, l = l₀ ++ ran ∧ ∀ es h, TcpRel mem laws config key cookieKey deviceMtu s (l ++ es) h →
    (TextTimed mem start → TextTimed mem s) ∧ ∀ nm since, TextSince mem start nm since →
      WaitedOn config key cookieKey deviceMtu l₀ (ran ++ es) nm → TextSince mem s nm since

theorem TextStood.refl : TextStood mem laws config key cookieKey deviceMtu s l s l :=
  ⟨[], (List.append_nil l).symm, fun _ _ _ => ⟨id, fun _ _ from_ _ => from_⟩⟩

theorem TextStood.later (kept : TextStood mem laws config key cookieKey deviceMtu start l₀ s l)
    (es : List TcpSettleEv) : TextStood mem laws config key cookieKey deviceMtu start l₀ s (l ++ es) := by
  obtain ⟨ran, rfl, waits⟩ := kept
  refine ⟨ran ++ es, List.append_assoc _ _ _, fun more h rel => ?_⟩
  rw [List.append_assoc] at rel
  simpa only [List.append_assoc] using waits _ h rel

/-- What `TextStood` says of the host now. -/
theorem TextStood.now (kept : TextStood mem laws config key cookieKey deviceMtu start l₀ s (l₀ ++ es))
    (rel : TcpRel mem laws config key cookieKey deviceMtu s (l₀ ++ es) h) (from_ : TextSince mem start nm since)
    (waited : WaitedOn config key cookieKey deviceMtu l₀ es nm) : TextSince mem s nm since := by
  obtain ⟨ran, same, waits⟩ := kept
  obtain rfl := List.append_cancel_left same
  exact (waits [] h (by simpa using rel)).2 nm since from_ (by simpa using waited)

theorem TextStood.timed (kept : TextStood mem laws config key cookieKey deviceMtu start l₀ s l)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) (timed : TextTimed mem start) : TextTimed mem s :=
  let ⟨_, _, waits⟩ := kept
  (waits [] h (by simpa using rel)).1 timed

/-- One call, which adds to its log after it changes the host, keeps the wait of text that waited through it. -/
theorem TextStood.of_call (timed : ∀ {es h}, TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) h →
      TextTimed mem s → TextTimed mem s')
    (call : ∀ {es h nm since}, TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) h →
      WaitedOn config key cookieKey deviceMtu l es nm → TextSince mem s nm since → TextSince mem s' nm since) :
    TextStood mem laws config key cookieKey deviceMtu s l s' l :=
  ⟨[], (List.append_nil l).symm, fun _ _ rel => ⟨timed rel, fun _ _ from_ waited => call rel waited from_⟩⟩

theorem TextStood.trans {mid : Tcp M Bf Rn Rw Ow} {l₁ : List TcpSettleEv}
    (first : TextStood mem laws config key cookieKey deviceMtu start l₀ mid l₁)
    (rel : TcpRel mem laws config key cookieKey deviceMtu mid l₁ h)
    (next : TextStood mem laws config key cookieKey deviceMtu mid l₁ s l) :
    TextStood mem laws config key cookieKey deviceMtu start l₀ s l := by
  obtain ⟨ran₁, rfl, waits₁⟩ := first
  obtain ⟨ran₂, rfl, waits₂⟩ := next
  refine ⟨ran₁ ++ ran₂, List.append_assoc _ _ _, fun es h' rel' =>
    ⟨(waits₂ es h' rel').1 ∘ (waits₁ [] h (by simpa using rel)).1, fun nm since from_ waited => ?_⟩⟩
  rw [List.append_assoc] at waited
  obtain ⟨before, after⟩ := waited.split rel (by simpa only [List.append_assoc] using rel')
  exact (waits₂ es h' rel').2 nm since ((waits₁ [] h (by simpa using rel)).2 nm since from_ (by simpa using before)) after

/-- Every call from a host of TCP's relation keeps `TextStood`. -/
theorem text_stood_keeps {Rel : Tcp M Bf Rn Rw Ow → List TcpSettleEv → List LayerEvSettle → Prop}
    (tcp : ∀ {s l h}, Rel s l h → TcpRel mem laws config key cookieKey deviceMtu s l h) :
    KeepsLog (tcpTakes mem) (tcpHostApiWithSettleOn mem memoryOf deviceMtu) (tcpForm config key cookieKey deviceMtu)
      tcpReadingWithSettle Rel fun s l _ => TextStood mem laws config key cookieKey deviceMtu start l₀ s l where
  grows es _ _ _ _ kept := kept.later es
  arrive es _ rel kept run _ _ _ :=
    (kept.trans (tcp rel) <| .of_call (fun rel' timed => timed.of_arrive (tcp rel) run rel')
      fun rel' waited from_ => from_.of_arrive (tcp rel) run rel' waited).later es
  offered es rel kept run _ _ _ :=
    (kept.trans (tcp rel) <| .of_call (fun rel' timed => timed.of_arrive (tcp rel) run rel')
      fun rel' waited from_ => from_.of_arrive (tcp rel) run rel' waited).later es
  refused _ kept run := by
    obtain rfl := Library.ok_inj ((refused_eq mem _ _ _).symm.trans run)
    exact kept
  call rel kept run := kept.trans (tcp rel) <| .of_call (fun rel' timed => timed.of_host_call (tcp rel) run rel')
    fun rel' waited from_ => from_.of_host_call (tcp rel) run rel' waited
  pull rel kept run := kept.trans (tcp rel) <| .of_call (fun rel' timed => timed.of_pull (tcp rel) run rel')
    fun _ _ from_ => from_.of_pull laws run
  header {_ _ _ _ rq _} := nomatch rq
  wrap {_ _ _ _ _ rq _ _} := nomatch rq
  returned {_ _ _ rq _ _ _} := nomatch rq
  want {_ _ _ _ _ rq} := nomatch rq
  prepare rel kept run := kept.trans (tcp rel) <| .of_call (fun rel' timed => timed.of_prepare (tcp rel) run rel')
    fun rel' waited from_ => from_.of_prepare (tcp rel) run rel' waited
  emit es _ rel₀ prepared len rel kept run _ _ := (kept.trans (tcp rel) <| .of_call
    (fun rel' timed => timed.of_emit (tcp rel₀) prepared len run (tcp rel) rel')
    fun rel' waited from_ => from_.of_emit (tcp rel₀) prepared len run rel' waited).later es
  unsent es _ rel₀ prepared rel kept run _ _ := (kept.trans (tcp rel) <| .of_call
    (fun rel' timed => timed.of_unsent (tcp rel₀) prepared run (tcp rel) rel')
    fun rel' waited from_ => from_.of_unsent (tcp rel₀) prepared run rel' waited).later es
  deferred _ _ rel kept run := kept.trans (tcp rel) <| .of_call (fun rel' timed => timed.of_deferred (tcp rel) run rel')
    fun rel' waited from_ => from_.of_deferred (tcp rel) run rel' waited
  unblocked rel kept run := kept.trans (tcp rel) <| .of_call (fun rel' timed => timed.of_unblocked (tcp rel) run rel')
    fun _ _ from_ => from_.of_unblocked laws run
  release kept run := by
    obtain rfl := Library.ok_inj ((release_eq mem _ _ _).symm.trans run)
    exact kept

#print axioms text_stood_keeps

end TcpTop
