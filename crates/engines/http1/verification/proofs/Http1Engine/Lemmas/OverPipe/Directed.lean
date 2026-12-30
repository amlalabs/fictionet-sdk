import Http1Engine.Effect.OverPipe.Up
import Http1Engine.Effect.OverPipe.Down

open Aeneas Aeneas.Std Result fictionet_engine_http1 fictionet_interface_streams
open Http1EngineReturns Streams.Pipe
set_option autoImplicit false

namespace Http1EngineOverPipe

variable {B H K C M : Type} {HEAD LINES PENDING USER WIRE N : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)
local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE
local notation "driver" => Http1Timeout.native (HEAD := HEAD) (LINES := LINES) (PENDING := PENDING)
  (USER := USER) (WIRE := WIRE) aR aM cB hH kK cC

structure State (B E M : Type) (N : Usize) where
  pp : pipe.Pipe N
  ov : pipe.End → over.Over pipe.End B
  eng : pipe.End → E
  mw : M
  pending : pipe.End → Option (fictionet_interface_byte_stream.Event B)
  fed : Option (fictionet_interface_byte_stream.Event B) := none
  retry : Bool := false
  did : Bool := false
  up : Option (Event B) := none

local notation "Both" => State B Engine M N
variable (mk : over.Make M B)
open Http1EnginePortIntake

def Ready (x : Both) := Connected x.pp ∧ ∀ e, Public aR aM cB hH kK cC (x.eng e)

private def pair {α : Type} (x y : α) : Nat → α
  | 0 => x
  | _ + 1 => y

/-- Read the existing joint step relation on two adjacent states. -/
def Directed (e : pipe.End) (act : Nat) (t : fictionet_core.Time) (cmd : Command B H)
    (x y : Both) : Prop :=
  (y.retry = true → act = 0) ∧ JStep aR aM cB hH kK cC mk
    (pair x.pp y.pp) (pair x.ov y.ov) (pair x.eng y.eng) (pair x.mw y.mw)
    (fun _ => e) (fun _ => act) (fun _ => t) (fun _ => y.fed) (fun _ => cmd)
    (fun _ => y.did) (fun _ => y.up) (fun _ => y.retry) (pair x.pending y.pending) 0

private theorem delivery_returns (ops : Supplied aR aM cB hH kK cC)
    {s : Engine} (past : Public aR aM cB hH kK cC s)
    (t : fictionet_core.Time) (ev : fictionet_interface_byte_stream.Event B) :
    ∃ next pending, Public aR aM cB hH kK cC next ∧
      Delivery aR aM cB hH kK cC s next t ev pending := by
  obtain ⟨⟨answer,next⟩, take⟩ := (past.calls ops).take_below t ev
  rcases answer with _ | back
  · exact ⟨_, none, past.more (.below t ev) (next := next) take, .inl ⟨take, rfl⟩⟩
  · obtain ⟨rfl,rfl⟩ := take_below_refused aR aM cB hH kK cC take
    exact ⟨_, some back, past, .inr ⟨take,rfl,rfl⟩⟩

open scoped Classical

noncomputable def replaceEnd (x : Both) (e : pipe.End) (s : Engine)
    (p : pipe.Pipe N) (o : over.Over pipe.End B) (m : M)
    (pending fed : Option (fictionet_interface_byte_stream.Event B))
    (retry did : Bool) (up : Option (Event B)) : Both where
  pp := p
  ov := Function.update x.ov e o
  eng := Function.update x.eng e s
  mw := m
  pending := Function.update x.pending e pending
  fed := fed
  retry := retry
  did := did
  up := up

theorem replace_ready {x : Both} (ready : Ready aR aM cB hH kK cC x)
    {p : pipe.Pipe N} (connected : Connected p) {s : Engine} (past : Public aR aM cB hH kK cC s)
    {e o m pending fed retry did up} :
    Ready aR aM cB hH kK cC (replaceEnd x e s p o m pending fed retry did up) := by
  refine ⟨connected, fun other => ?_⟩
  by_cases h : other = e
  · simpa [replaceEnd, h] using past
  · simpa [replaceEnd, h] using ready.2 other

theorem directed_returns (ops : Supplied aR aM cB hH kK cC)
    (law : Streams.Over.MakeLaw aR mk) (make : Makes mk)
    (e : pipe.End) (act : Nat) (t : fictionet_core.Time) (cmd : Command B H)
    (x : Both) (ready : Ready aR aM cB hH kK cC x) :
    ∃ y, Ready aR aM cB hH kK cC y ∧ Directed aR aM cB hH kK cC mk e act t cmd x y := by
  have past := ready.2 e
  have available := past.calls ops
  match act with
  | 0 =>
    cases held : x.pending e with
    | some ev =>
      obtain ⟨s, pending, after, deliver⟩ := delivery_returns aR aM cB hH kK cC ops past t ev
      refine ⟨replaceEnd x e s x.pp (x.ov e) x.mw pending (some ev) true false none,
        replace_ready aR aM cB hH kK cC ready ready.1 after, ?_⟩
      simp +contextual [Directed, pair, JStep, replaceEnd, held, deliver]
    | none =>
      obtain ⟨fed, o, p, result⟩ := up_returns aR cB (x.ov e) t law make ops.read ready.1 x.mw
      obtain ⟨m, read, connected⟩ := result
      have feed : ∃ s pending, Public aR aM cB hH kK cC s ∧
          Feed aR aM cB hH kK cC (x.eng e) s t fed pending := by
        cases fed
        · exact ⟨_,none,past,by exact ⟨rfl,rfl⟩⟩
        · exact delivery_returns aR aM cB hH kK cC ops past t _
      obtain ⟨s, pending, after, delivered⟩ := feed
      refine ⟨replaceEnd x e s p o m pending fed false false none,
        replace_ready aR aM cB hH kK cC ready connected after, ?_⟩
      simp +contextual [Directed, pair, JStep, replaceEnd, held, read, delivered]
  | 1 =>
    obtain ⟨⟨o,p,s⟩, sent, connected, after⟩ := down_returns aR aM cB hH kK cC ops t _ (x.ov e) _ past ready.1
    refine ⟨replaceEnd x e s p o x.mw (x.pending e) none false false none,
      replace_ready aR aM cB hH kK cC ready connected after, ?_⟩
    simp +contextual [Directed, pair, JStep, replaceEnd, sent]
  | 2 =>
    obtain ⟨⟨answer,s⟩, call⟩ := available.take_above t cmd
    have after := past.more (next := s) (match answer with
      | .Ok _ => .above t cmd | .Err why => .refusedAbove t cmd why) (by
        rcases answer with ⟨⟩ | why <;> exact call)
    refine ⟨replaceEnd x e s x.pp (x.ov e) x.mw (x.pending e) none false false none,
      replace_ready aR aM cB hH kK cC ready ready.1 after, ?_⟩
    rcases answer with ⟨⟩ | why
    · simp +contextual [Directed, pair, JStep, replaceEnd, call]
    · have same := (take_above_refused aR aM cB hH kK cC call).1
      subst s
      simp +contextual [Directed, pair, JStep, replaceEnd, call]
  | 3 =>
    obtain ⟨⟨did,s⟩, call⟩ := available.step t
    refine ⟨replaceEnd x e s x.pp (x.ov e) x.mw (x.pending e) none false did none,
      replace_ready aR aM cB hH kK cC ready ready.1 (past.more (.step t did) call), ?_⟩
    simp +contextual [Directed, pair, JStep, replaceEnd, call]
  | _ + 4 =>
    obtain ⟨⟨up,s⟩, call⟩ := available.give_above
    refine ⟨replaceEnd x e s x.pp (x.ov e) x.mw (x.pending e) none false false up,
      replace_ready aR aM cB hH kK cC ready ready.1 (past.more (.giveAbove up) call), ?_⟩
    simp +contextual [Directed, pair, JStep, replaceEnd, call]

end Http1EngineOverPipe
