import RfcFormTcpCalls.Sizes
import TcpLayer.Inv.TopInv.TcpTopRel

/-! # A place gets memory of another size

`Resized`: what the host is configured with when a settlement gives the place `at_` other memory. The connections
that have a name keep theirs; the next connections of the place get the new one. -/

open Aeneas Aeneas.Std fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerSettle

/-- `config'` is `config` with `sizes` for the connections of the place `at_` that are not in `named`. -/
structure Resized (config config' : TcpHostConfig) (named : List Nat) (at_ : Nat) (sizes : Option RowPlaces) : Prop where
  limits : config'.toConfig = config.toConfig
  kept : ∀ nm ∈ named, config'.places nm = config.places nm
  fresh : ∀ nm ∉ named, config'.places nm = (if at_ = nameRow nm then sizes else none).getD (config.places nm)

namespace Resized

variable {config config' : TcpHostConfig} {named : List Nat} {at_ : Nat} {sizes : Option RowPlaces}

theorem elsewhere (step : Resized config config' named at_ sizes) {nm : Nat} (other : at_ ≠ nameRow nm) :
    config'.places nm = config.places nm := by
  by_cases member : nm ∈ named
  · exact step.kept nm member
  · rw [step.fresh nm member, ite_eq_right other]; rfl

theorem of_none (step : Resized config config' named at_ none) : config' = config := by
  have places : config'.places = config.places := funext fun nm => by
    by_cases member : nm ∈ named
    · exact step.kept nm member
    · rw [step.fresh nm member, ite_self]; rfl
  obtain ⟨_, _⟩ := config
  obtain ⟨_, _⟩ := config'
  exact congr (congrArg _ step.limits) places

/-- The connections that have a name keep their buffers. -/
theorem sameFor (step : Resized config config' named at_ sizes) (deviceMtu : U32) :
    SameFor named (tcpNamedConfigOf config.receive_bytes deviceMtu) (tcpNamedConfigOf config'.receive_bytes deviceMtu) :=
  ⟨fun _ => rfl, fun nm member _ => by simp only [tcpNamedConfigOf, TcpHostConfig.receive_bytes, step.kept nm member]⟩

end Resized

/-- What crossed the boundary reads no buffer's size. -/
theorem kept_resized {bytes bytes' : Nat → Usize} {deviceMtu : U32} {key : Std.Array U8 32#usize}
    {cookies : Option Cookie.Tag} {l : List (CallsEv Msg)} {h : List LayerEv}
    (sizes : SameFor (names (toHostLog l)) (tcpNamedConfigOf bytes deviceMtu) (tcpNamedConfigOf bytes' deviceMtu))
    (kept : Kept (tcpHostForm bytes deviceMtu key cookies) tcpReading l h) :
    Kept (tcpHostForm bytes' deviceMtu key cookies) tcpReading l h :=
  ⟨sizes.formAllowed kept.allowed, kept.below, kept.above, kept.up, kept.down⟩

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config config' : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}

/-- The latest time of a log reads no buffer's size. -/
theorem latest_resized (l : List (CallsEv Msg)) :
    (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l =
      (tcpHostForm config'.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l := by
  induction l with
  | nil => rfl
  | cons _ _ ih => exact congrArg (max _) ih

/-- The clock of the host reads no buffer's size. -/
theorem _root_.TcpLayerTopInv.ClockInv.resized (clock : ClockInv mem laws config key cookieKey deviceMtu s l)
    (limits : config'.toConfig = config.toConfig) : ClockInv mem laws config' key cookieKey deviceMtu s l :=
  { clock with
    clock_eq := clock.clock_eq.trans (latest_resized l)
    owed_room := limits ▸ clock.owed_room }

end TcpLayerSettle
