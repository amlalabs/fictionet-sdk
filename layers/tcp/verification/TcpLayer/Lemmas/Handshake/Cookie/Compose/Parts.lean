import TcpLayer.Lemmas.Handshake.Cookie.Compose.Choice
import TcpLayer.Lemmas.Handshake.Specs.ListenerTakes
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs

/-!
# Small facts the composed seated step reads

* `localBound_of_takes`: a listener that takes the segment is bound to the
  pair's local address, if bound at all;
* `cookieEs_one`: the <ACK>'s reactions hold one congestion record, last;
* `callTime_le`: the call time of the host's clock is at most the clock.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopInv TcpLayerTopHandshakeArriveBase

set_option autoImplicit false

namespace TcpLayerCookieCompose

variable {M Bf Rn Rw Ow : Type}

/-- A listener that takes the segment is bound to the pair's local address,
if bound at all. -/
theorem localBound_of_takes {mem : memory.Memory M Bf Rn Rw Ow} {s : Tcp M Bf Rn Rw Ow}
    {row : conn.Conn Bf Rn} {net : fictionet_proto_tcp.segment.Network} {sp dp : U16}
    (takes : TcpLayerTopHandshakeSpecs.ListenerTakes mem s row net sp dp) :
    ∀ a, boundToAddr row.bound = some a → (netSwap (netOf net)).localAddress = a := by
  intro a ha
  have hbd := takes.1.2.2
  cases hrb : row.bound with
  | Any => rw [hrb] at ha; cases ha
  | V4 b4 =>
    rw [hrb] at ha hbd
    cases hnn : net with
    | V4 s4 d4 =>
      rw [hnn] at hbd
      simp [boundToAddr] at ha
      subst a
      simp only [hbd, netSwap, netOf, TcpProtoSpec.Network.localAddress]
    | V6 _ _ => rw [hnn] at hbd; cases hbd
  | V6 b6 =>
    rw [hrb] at ha hbd
    cases hnn : net with
    | V4 _ _ => rw [hnn] at hbd; cases hbd
    | V6 s6 d6 =>
      rw [hnn] at hbd
      simp [boundToAddr] at ha
      subst a
      simp only [hbd, netSwap, netOf, TcpProtoSpec.Network.localAddress]

/-- The <ACK>'s reactions hold one congestion record, after the urgent report. -/
theorem cookieEs_one (t : Nat) (optUrg : Option Nat) (cv : CongestionVars) :
    ∀ i t' c, (TcpLayerCookieHost2.cookieEs t optUrg cv : List (Entry Msg))[i]? =
        some (.congestion t' c) →
      ∀ e ∈ (TcpLayerCookieHost2.cookieEs t optUrg cv : List (Entry Msg)).take i, ∀ t'' c'',
        e ≠ .congestion t'' c'' := by
  intro i t' c hi e he t'' c'' heq
  subst heq
  cases optUrg with
  | none =>
    rcases i with _ | i
    · simp at he
    · simp [TcpLayerCookieHost2.cookieEs, TcpLayerTopDataProcBurst.optEntry] at hi
  | some n =>
    rcases i with _ | _ | i
    · simp at he
    · simp [TcpLayerCookieHost2.cookieEs, TcpLayerTopDataProcBurst.optEntry] at he
    · simp [TcpLayerCookieHost2.cookieEs, TcpLayerTopDataProcBurst.optEntry] at hi

/-- The <ACK>'s reactions are reaction entries of the go step: an urgent
report or a congestion record. -/
theorem cookieEs_ackObs (t : Nat) (optUrg : Option Nat) (cv : CongestionVars) :
    ∀ e ∈ (TcpLayerCookieHost2.cookieEs t optUrg cv : List (Entry Msg)),
      TcpLayerTopDataGeneralGoAckObs.ReactEntry e := by
  intro e he
  simp only [TcpLayerCookieHost2.cookieEs, List.mem_append, List.mem_singleton] at he
  rcases he with he | rfl
  · cases optUrg with
    | none => simp [TcpLayerTopDataProcBurst.optEntry] at he
    | some n =>
      simp only [TcpLayerTopDataProcBurst.optEntry_some, List.mem_singleton] at he
      subst he
      exact Or.inr (Or.inl ⟨_, _, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))

/-- The call time of a clock is at most the clock. -/
theorem callTime_le (now : U64) : Machines.callTime now ≤ now.val := Nat.min_le_left _ _

end TcpLayerCookieCompose
