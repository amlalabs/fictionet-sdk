import TcpLayer.Lemmas.ReceiveGives.ReadNow
import TcpLayer.Lemmas.ReceiveGives.SamePair
import TcpLayer.Top.Calls.CallStreams
import TcpLayer.Top.Calls.EndRules

/-! # Octets that TCP would give now

`octets_shown`: what a RECEIVE would give next, by a record that goes on with it, comes behind what the connection in place has as
received. The record that goes on may be read as other logs than the one of the run. So the log there is another one, `alt` and then
`new`; it meets the rules of one end, and call by call it has the gists of the connection's log, which is all that `received_next` asks
to put it beside the log of the other end. -/

open Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpLayerTopJoin TcpLayerReceiveGives
open TcpProtoSpec.TwoEnds (EndOk)

set_option autoImplicit false

namespace TcpTop

local notation "Msg" => fictionet_interface_datagrams.IcmpMessage

variable {Secret : Type} {cfgOf then_ : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
  {cookies : Option Cookie.Tag} {sackRuns : Nat → Nat}
  {cs cs' : Nat → List (Inc Msg)} {before after : List (HostEv Msg)} {nm k : Nat} {z : Inc Msg}
  {es : List TcpSettleEv} {done xs : List LayerEvSettle}

local notation "settleForm" =>
  formWithSettle fun l => formWithResolution Msg cfgOf secret tolPpm cfg sackRuns cookies (SettledBefore l)

theorem octets_shown (reads : HostReads cfgOf secret tolPpm cfg (before ++ after) cs cookies) (named : nm ∈ names (before ++ after))
    (at_ : (cs nm)[k]? = some z) (opens : ∀ k x, (subLog nm (before ++ after))[k]? = some x → x.ev.isOpen = true → k = 0)
    (place : InPlace (cs nm) k z (subLog nm before).length)
    (now : HostReads then_ secret tolPpm cfg (before ++ toHostLog (project es)) cs' cookies)
    (answered : CallsAnswered xs) (below : (project es).flatMap CallsEv.below = [])
    (above : es.flatMap (settleForm).above = tookAbove tcpReadingWithSettle done xs)
    (up : List.Forall₂ tcpReadingWithSettle.up (ups xs) (es.flatMap (settleForm).up))
    (noOpen : ∀ q, .above (.call (.inl q)) ∈ xs → OpensNone q.1) (given : ((callsIn xs).flatMap (octetsTaken nm)).flatten ≠ []) :
    ∃ (alt : Nat → List (Entry Msg)) (new : List (Entry Msg)) (net : Network) (a : Agreed),
      alt 0 = [] ∧ (∀ {m m'}, m ≤ m' → alt m <+: alt m') ∧ EndOk net ((then_ secret).of nm) a (alt (subLog nm before).length ++ new) ∧ Unbegun new ∧
      (∀ m ≤ (subLog nm before).length, gists (alt m) = gists (logTo (cs nm) k z m)) ∧
      receivedStream (alt (subLog nm before).length ++ new) =
        receivedStream (logTo (cs nm) k z (subLog nm before).length) ++ ((callsIn xs).flatMap (octetsTaken nm)).flatten := by
  have still := still_in_call (sackRuns := sackRuns) now below above noOpen nm
  have taken := (streams_added (after := []) (nm := nm) (by rwa [List.append_nil])).2.trans
    (congrArg List.flatten (octets_in_order answered above up nm).2)
  rw [← taken] at given ⊢
  obtain ⟨x, here⟩ := List.exists_mem_of_ne_nil (subLog nm (toHostLog (project es))) fun none_ => given (by rw [none_]; rfl)
  have named' := mem_names_of_conn_mem (List.mem_append_right before (TcpLayerCookie.conn_mem_of_mem_subLog here))
  have split (l l' : List (HostEv Msg)) : (subLog nm (l ++ l')).map Tagged.ev = (subLog nm l).map Tagged.ev ++ (subLog nm l').map Tagged.ev := by
    rw [Uniq.subLog_append, List.map_append]
  have size : ((subLog nm before).map Tagged.ev).length = (subLog nm before).length := List.length_map _
  obtain ⟨j, y, new, there, same, longer, quiet, received⟩ := read_now reads named at_ (split _ _) (fun k e is open_ => by
    rw [List.getElem?_map] at is
    obtain ⟨x, at', rfl⟩ := Option.map_eq_some_iff.mp is
    exact opens k x at' open_) (by rwa [size]) now named' (split _ _) still given
  rw [size] at same longer received
  rw [longer] at received
  obtain ⟨net, -, ends⟩ := end_of_log now named' (List.mem_of_getElem? there)
  obtain ⟨rest, begins⟩ := log_begins (cs' nm) j y ((subLog nm before).length + ((subLog nm (toHostLog (project es))).map Tagged.ev).length)
  rw [longer] at begins
  exact ⟨logTo (cs' nm) j y, new, net, y.agreed, log_zero now named' there, log_grows _ _ _, (begins ▸ ends).prefix, quiet, same, received⟩

end TcpTop
