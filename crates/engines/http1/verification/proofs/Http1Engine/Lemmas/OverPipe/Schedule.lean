import Http1Engine.Lemmas.OverPipe.Directed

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
local notation "Both" => State B Engine M N
variable (mk : over.Make M B)
open Http1EnginePortIntake

theorem schedule (ops : Supplied aR aM cB hH kK cC)
    (law : Streams.Over.MakeLaw aR mk) (make : Makes mk)
    (who : Nat → pipe.End) (act : Nat → Nat) (now : Nat → fictionet_core.Time)
    (command : Nat → Command B H) (initial : Both)
    (valid : Ready aR aM cB hH kK cC initial) :
    ∃ trace : Nat → Both, trace 0 = initial ∧
      ∀ i, Directed aR aM cB hH kK cC mk (who i) (act i) (now i) (command i)
        (trace i) (trace (i+1)) := by
  let Valid := { x : Both // Ready aR aM cB hH kK cC x }
  have step (i : Nat) (x : Valid) :
      ∃ y : Valid, Directed aR aM cB hH kK cC mk (who i) (act i) (now i) (command i) x.val y.val := by
    obtain ⟨y, after, move⟩ := directed_returns aR aM cB hH kK cC mk ops law make
      (who i) (act i) (now i) (command i) x.val x.property
    exact ⟨⟨y,after⟩,move⟩
  let trace := Nat.rec (motive := fun _ => Valid) ⟨initial,valid⟩
    (fun i x => Classical.choose (step i x))
  exact ⟨fun i => (trace i).val, rfl, fun i => Classical.choose_spec (step i (trace i))⟩

end Http1EngineOverPipe
