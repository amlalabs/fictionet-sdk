import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataKept

variable {cookieKey : Option TcpCookieKey}

theorem now_le_clock {receiveBytes : Usize} {key : Std.Array U8 32#usize}
    (l : List (CallsEv Msg)) (now : U64) :
    callTime now ≤ (tcpHostForm receiveBytes key (tcpCookieTags cookieKey)).clock l now :=
  Nat.le_max_left _ _

theorem latest_le_append_left {E B U W D : Type} (r : Rfc E B U W D) (l es : List E) :
    r.latest l ≤ r.latest (l ++ es) := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a t ih =>
    simp only [List.cons_append, Rfc.latest]
    omega

theorem owedState_append_hosts {Message : Type} {l : List (CallsEv Message)} {st : OwedState}
    {es : List (CallsEv Message)}
    (hq : owedState l = some st)
    (hstep : ∀ e ∈ es, owedStep st e = some st) :
    owedState (l ++ es) = some st := by
  unfold owedState at hq ⊢
  rw [owedFrom_append, hq]
  dsimp only [Option.bind_some]
  induction es with
  | nil => rfl
  | cons a rest ih =>
    simp only [owedFrom, hstep a List.mem_cons_self]
    exact ih (fun e he => hstep e (List.mem_cons_of_mem _ he))

theorem pendingReports_append_hosts {Message : Type} {l : List (CallsEv Message)}
    {prs : List (Nat × Report)} {es : List (CallsEv Message)}
    (hp : pendingReports l = some prs)
    (hstep : ∀ e ∈ es, reportsStep prs e = some prs) :
    pendingReports (l ++ es) = some prs := by
  unfold pendingReports at hp ⊢
  rw [pendingReportsFrom_append, hp]
  dsimp only [Option.bind_some]
  induction es with
  | nil => rfl
  | cons a rest ih =>
    simp only [pendingReportsFrom, hstep a List.mem_cons_self]
    exact ih (fun e he => hstep e (List.mem_cons_of_mem _ he))

end TcpLayerTopDataKept
