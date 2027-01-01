import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedRfc
import StackProofs.Top.Glue.PollEntryIpConfiguredReasmWire
import StackProofs.Effect.Tx.LinkIpChain

/-! # The steps of IP show what the calls say -/

open fictionet_layer_ip IpLayerTop
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

/-- The steps `es` show what the calls `xs` say, after the calls `h`. -/
structure Tells (c₀ : Config) (h xs : List IpEv) (es : List IpNativeRoutedEv) : Prop where
  below : es.flatMap (ipNativeRoutedBelow c₀) = tookBelow RfcFormIpReading.ipReading h xs
  above : es.flatMap (ipNativeRoutedAbove c₀) = tookAbove RfcFormIpReading.ipReading h xs
  up : List.Forall₂ RfcFormIpReading.ipReading.up (ups xs) (es.flatMap (ipNativeRoutedUp c₀))
  down : List.Forall₂ RfcFormIpReading.ipReading.down (downs xs) (es.flatMap (ipNativeRoutedDown c₀))

end StackGlue.Poll
