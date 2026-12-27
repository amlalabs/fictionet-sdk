import IpLayer.Top.Form.Draws4
import StackProofs.Lemmas.LeftOnly
import StackProofs.Top.Control.History

/-! # Why IP left each packet alone

`IpLeftOnly`: the clause of the whole-stack statement on the packets IP left alone, where every event of the
record up to there is covered (`CoveredEvent`), as in `Controlled`. -/

open Aeneas.Std
open fictionet_layer_ip
open FictionetSpec.Ip.Host
open IpLayerTop StackAccept

set_option autoImplicit false

namespace StackGlue.Poll

variable {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
  {ctor : Whole.State → Prop} {l : List IpNativeRoutedEv} {h : List IpEv}

/-- Each packet IP left alone is one the rules let it leave, for the reason `IpBusy` asks, when every event
before it is covered. -/
abbrev IpLeftOnly (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128) (six₀ : StartSix)
    (ctor : Whole.State → Prop) (l : List IpNativeRoutedEv) (h : List IpEv) : Prop :=
  LeftOnly (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading
    (fun done b => (∀ e ∈ done, CoveredEvent c₀ e) →
      IpBusy c₀ (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) done b) l h

/-- The clause as the text has it, for a record of covered events. -/
theorem IpLeftOnly.covered (left : IpLeftOnly c₀ e4₀ g4 g6 six₀ ctor l h) (covered : ∀ e ∈ l, CoveredEvent c₀ e) :
    LeftOnly (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading
      (IpBusy c₀ (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor)) l h := by
  intro before b after same
  obtain ⟨done, later, rfl, kept, control, busy⟩ := left before b after same
  exact ⟨done, later, rfl, kept, control, busy fun e inside => covered e (List.mem_append_left _ inside)⟩

end StackGlue.Poll
