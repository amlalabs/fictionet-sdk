import DhcpEngine.ClientCalls
import FictionetEngineDhcp.Groups.Client_Insts_CoreCloneClone_clone
import FictionetEngineDhcp.Groups.builder_Builder_build_in
import FictionetEngineDhcp.Groups.Client_impl_phase
import FictionetEngineDhcp.Groups.Client_impl_now
import FictionetEngineDhcp.Groups.Client_addresses
import FictionetEngineDhcp.Groups.Client_queued
import FictionetEngineDhcp.Groups.Client_fallback_loop
import FictionetEngineDhcp.Groups.Client_wake
import FictionetEngineDhcp.Groups.Client_step
import FictionetEngineDhcp.Groups.Client_give
import FictionetEngineDhcp.Groups.Client_take_above
import FictionetEngineDhcp.Groups.Client_take_below
import FictionetEngineDhcp.Groups.Client_encode

/-! # Every public call on a DHCP client returns

The Rust constructor takes a builder, the opening time and the supplied
arenas. Every call that can change the client extends the history, whatever
the returned answer. Reading a query or encoding a send leaves it unchanged.
The program can choose a fresh entropy source for each call. When the
storage supports cloning, either copy can continue the history. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpReturns

variable {B M O Q V W S : Type} (read : core.convert.AsRef B (Slice U8))
    (cl : core.clone.Clone B) (inst : Memory M B O Q V W S)

/-- An error, a handback, an empty output and a refusal all count. -/
def Returns {T : Type} (call : Result T) : Prop := ∃ result, call = ok result

local notation "State" => Client B M O Q V W S

inductive Reached : State → Prop where
  | built {A : Type} (b : builder.Builder A) (opened : fictionet_core.Time) (arenas : Arenas B M O Q V W S)
      {c : State} (made : builder.Builder.build_in inst b opened arenas = ok (.Ok c)) : Reached c
  | cloned {c c' : State} (before : Reached c)
      (offers : core.clone.Clone O) (outputs : core.clone.Clone Q) (values : core.clone.Clone V)
      (vendors : core.clone.Clone W) (scratch : core.clone.Clone S)
      (run : Client.Insts.CoreCloneClone.clone cl inst offers outputs values vendors scratch c =
        ok c') : Reached c'
  | step {c c' : State} (before : Reached c) {E : Type} (source : Entropy E)
      (draws : Draws source) (now : fictionet_core.Time) (e : E) (taken : Bool)
      (run : Client.step read cl inst source c now e = ok (taken, c')) : Reached c'
  | takeBelow {c c' : State} (before : Reached c) {E : Type} (source : Entropy E)
      (draws : Draws source) (now : fictionet_core.Time) (e : E) (m : Received B) (answer : core.result.Result Unit (Received B))
      (run : Client.take_below read cl inst source c now e m = ok (answer, c')) : Reached c'
  | takeAbove {c c' : State} (before : Reached c) {E : Type} (source : Entropy E)
      (draws : Draws source) (e : E) (input : Application B) (answer : Answer)
      (run : Client.take_above read cl inst source c e input = ok (answer, c')) : Reached c'
  | give {c c' : State} (before : Reached c) {E : Type} (source : Entropy E)
      (draws : Draws source) (e : E) (out : Option (Output B))
      (run : Client.give read cl inst source c e = ok (out, c')) : Reached c'

structure Queries (c : State) : Prop where
  phase : Returns (Client.impl.phase read cl inst c)
  address : Returns (Client.address read cl inst c)
  addresses : Returns (Client.addresses read cl inst c)
  queued : Returns (Client.queued read cl inst c)
  wake : Returns (Client.wake read cl inst c)
  fallback : ∀ row, Returns (Client.fallback read cl inst c row)

structure AtState (c : State) : Prop extends Queries read cl inst c where
  now : Returns (Client.impl.now read cl inst c)
  start_encode : ∀ send out, Returns (Client.start_encode inst c send out)
  encode : ∀ send out, Returns (Client.encode inst c send out)
  clone : ∀ (offers : core.clone.Clone O) (outputs : core.clone.Clone Q)
    (values : core.clone.Clone V) (vendors : core.clone.Clone W) (scratch : core.clone.Clone S),
    Total offers.clone → Total outputs.clone → Total values.clone → Total vendors.clone →
    Total scratch.clone →
    Returns (Client.Insts.CoreCloneClone.clone cl inst offers outputs values vendors scratch c)
  step : ∀ {E : Type} (source : Entropy E), Draws source → ∀ t e,
    Returns (Client.step read cl inst source c t e)
  take_below : ∀ {E : Type} (source : Entropy E), Draws source → ∀ t e m,
    Returns (Client.take_below read cl inst source c t e m)
  take_above : ∀ {E : Type} (source : Entropy E), Draws source → ∀ e input,
    Returns (Client.take_above read cl inst source c e input)
  give : ∀ {E : Type} (source : Entropy E), Draws source → ∀ e,
    Returns (Client.give read cl inst source c e)

def Construction : Prop :=
  BuilderCalls inst → ∀ {A : Type} (b : builder.Builder A) opened arenas,
    Returns (builder.Builder.build_in inst b opened arenas)

def PublicReturns : Prop :=
  Construction inst ∧
    (Supplied read cl inst → ∀ c, Reached read cl inst c → AtState read cl inst c)

end DhcpReturns
