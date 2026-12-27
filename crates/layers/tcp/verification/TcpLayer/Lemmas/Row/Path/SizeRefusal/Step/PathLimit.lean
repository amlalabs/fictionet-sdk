import TcpLayer.Lemmas.Row.Path.SizeRefusal.Step.Next
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Timer.EmptyProto
import RfcFormTcpHeldEveryReading
import TcpLayer.Lemmas.Row.Path

/-! # The size refusal is a path reduction under every reading

`PathLimitOk` (RFC 1191 section 6.4, RFC 8201 section 5.4, RFC 9293 section
3.7.1) asks that a size refusal logged as a path reduction (`pathLimited`)
lower the connection's path limit under every reading of the log before it.
Under the reading the row matches, the limit lowers it (`lowers_of_send_lowered`);
every other reading agrees (`lowersPath_hostReads_eq_any`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowPath

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerSizeRefusal

variable {cookies : Option TcpProtoSpec.Cookie.Tag}

/-- The limit lowers the path limit of the record's current log, under every
reading of the host log. -/
theorem size_lowersPath (rb : Usize) (key : Std.Array U8 32#usize)
    {L : List (HostEv Msg)} {cs cs₀ : Nat → List (Inc Msg)} {nm : Nat}
    {init : List (Inc Msg)} {inc : Inc Msg} {cap : Nat}
    (hR : HostReads (tcpLocalConfigOf rb deviceMtu) key 0 tcpEndpointConfig L cs cookies)
    (hR₀ : HostReads (tcpLocalConfigOf rb deviceMtu) key 0 tcpEndpointConfig L cs₀ cookies)
    (named : nm ∈ names L) (selected : cs nm = init ++ [inc])
    (clean : Uniq.AllReopenClean (cs nm)) (listenClean : Uniq.AllListenStartClean (cs nm))
    (openFirst : Uniq.OpenFirst (subLog nm L))
    (live : ended inc.proto = false)
    (started : inc.proto ≠ [] ∨ ∃ e ∈ inc.own, e.isOpen = true)
    (lowers : fixedHeaderLen + leastDeviceMss ≤ cap ∧
      cap < cfgPath deviceMtu rb key (pairVersion inc.pair) inc.proto) :
    lowersPath (tcpLocalConfigOf rb deviceMtu key) cs₀ L nm inc.pair cap = true := by
  have last : (cs nm).getLast? = some inc := by rw [selected]; simp
  have passiveFirst : Uniq.PassiveFirst (subLog nm L) := Uniq.passiveFirst_of_hostRules hR.2 nm
  rw [← lowersPath_hostReads_eq_any hR hR₀ named clean listenClean openFirst passiveFirst last live
    started inc.pair cap]
  have reads := hR.1 nm named
  have length : (subLog nm L).length = ((cs nm).map fun d => d.own.length).sum :=
    length_eq_own_sum reads
  unfold lowersPath
  rw [length, current_total (cs nm) last]
  dsimp only
  exact decide_eq_true lowers

theorem sizeCalls_mem {nm : Nat} {pair : Lookup.Pair AddressesRoutes.Address} {t L : Nat}
    {tx : Tx} {more : SendMore} {current : Option CongestionVars} {x : CallsEv Msg}
    (member : x ∈ sizeCalls nm pair t L tx more current) :
    x = .pathLimited nm pair t L tx more false ∨ x.sizeQuiet = true := by
  cases current <;>
    simp only [sizeCalls, sizeCongestionTail, Option.toList_none, Option.toList_some,
      List.map_nil, List.map_cons, List.mem_cons, List.not_mem_nil, or_false] at member
  · exact Or.inl member
  · rcases member with same | same
    · exact Or.inl same
    · subst same; exact Or.inr rfl

/-- `PathLimitOk` across the calls of a lowering size refusal. -/
theorem pathLimitOk_append_sizeCalls {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig} {log : List (CallsEv Msg)}
    {nm : Nat} {pair : Lookup.Pair AddressesRoutes.Address} {t L : Nat} {tx : Tx}
    {more : SendMore} {current : Option CongestionVars}
    (h : PathLimitOk cfgOf secret tolPpm cfg log cookies)
    (lowered : ∀ cs, HostReads cfgOf secret tolPpm cfg (toHostLog log) cs cookies →
      lowersPath (cfgOf secret) cs (toHostLog log) nm pair L = true) :
    PathLimitOk cfgOf secret tolPpm cfg (log ++ sizeCalls nm pair t L tx more current)
      cookies := by
  intro i x hi cs hr
  by_cases hlt : i < log.length
  · rw [List.getElem?_append_left hlt] at hi
    rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hr ⊢
    exact h i x hi cs hr
  · rw [List.getElem?_append_right (by omega)] at hi
    rcases sizeCalls_mem (List.mem_of_getElem? hi) with same | quiet
    · subst same
      have first : i - log.length = 0 := by
        by_contra later
        obtain ⟨k, hk⟩ : ∃ k, i - log.length = k + 1 := ⟨i - log.length - 1, by omega⟩
        rw [hk] at hi
        cases current with
        | none => cases k <;> simp [sizeCalls, sizeCongestionTail] at hi
        | some c =>
          cases k with
          | zero => simp [sizeCalls, sizeCongestionTail] at hi
          | succ k => simp [sizeCalls, sizeCongestionTail] at hi
      have atLog : i = log.length := by omega
      subst atLog
      rw [List.take_left' rfl] at hr ⊢
      exact lowered cs hr
    · exact sizeRefusalOk_of_quiet quiet

/-- The last two rules of the form across the calls of a lowering size refusal. -/
theorem pathAndReceiveOk_append_sizeCalls {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig} {log : List (CallsEv Msg)}
    {nm : Nat} {pair : Lookup.Pair AddressesRoutes.Address} {t L : Nat} {tx : Tx}
    {more : SendMore} {current : Option CongestionVars} {settled : Nat → Nat → Prop}
    (h : PathAndReceiveOk cfgOf secret tolPpm cfg log cookies settled)
    (lowered : ∀ cs, HostReads cfgOf secret tolPpm cfg (toHostLog log) cs cookies →
      lowersPath (cfgOf secret) cs (toHostLog log) nm pair L = true) :
    PathAndReceiveOk cfgOf secret tolPpm cfg (log ++ sizeCalls nm pair t L tx more current)
      cookies settled :=
  ⟨pathLimitOk_append_sizeCalls h.1 lowered, hostReceiveRefusedOk_append h.2 fun x member => by
    cases current <;>
      simp only [sizeCalls, sizeCongestionTail, Option.toList_none, Option.toList_some,
        List.map_nil, List.map_cons, List.mem_cons, List.not_mem_nil, or_false] at member
    · subst member; rfl
    · rcases member with rfl | rfl <;> rfl⟩

end TcpLayerSizeRefusal
