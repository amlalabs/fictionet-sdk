import TcpLayer.Lemmas.RouteFree
import TcpLayer.Top.Join.NamesOpened

/-! # The keep-alive interval of a connection is short

A log has a keep-alive only from a call of the program on the connection, and a call that turns it on is read
with the interval the layer keeps, at most a quarter of what 64 bits hold. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerTopRouteFree

set_option autoImplicit false

namespace TcpLayerLetGo

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
  {cs : Nat → List (Inc Msg)}

private theorem setting_short {setting : fictionet_interface_streams.tcp.TcpSetting} {ms : Nat}
    (asks : tcpSettingAsk setting = .setKeepAlive true ms) : ms < 2 ^ 62 := by
  cases setting with
  | KeepAliveMs given =>
    simp only [tcpSettingAsk] at asks
    split at asks <;> cases asks
    unfold tcpClampIdleMs
    rw [U64.max_eq]
    split <;> [skip; split] <;> omega
  | HopLimit hops => cases hops <;> simp only [tcpSettingAsk] at asks <;> (try split at asks) <;> cases asks
  | _ => cases asks

private theorem asked_short {done : List LayerEv} {ms : Nat}
    (asked : (∃ nm, .call nm (.setKeepAlive true ms) ∈ tookAbove tcpReading [] done) ∨
      ∃ o, .opens o (.setKeepAlive true ms) ∈ tookAbove tcpReading [] done) : ms < 2 ^ 62 := by
  rcases asked with ⟨nm, asked⟩ | ⟨o, asked⟩ <;>
    obtain ⟨_, w, -, reads⟩ := (mem_tookAbove _ _ _ asked).resolve_right (by simp [tcpReading]) <;>
    cases w with
    | unit rq | request rq => exact nomatch rq
    | refusal => cases reads
    | call q =>
      obtain ⟨call, data⟩ := q
      cases call with
      | Set who setting => first | exact setting_short (Above.call.inj reads).2.symm | cases reads
      | _ => cases reads

/-- A keep-alive that is on, in any reading, has an interval under 2^62 milliseconds. -/
theorem keep_alive_short (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog l)) {inc : Inc Msg} (member : inc ∈ cs nm)
    (on : (keepAliveNow tcpEndpointConfig (entries inc.log)).1 = true) :
    (keepAliveNow tcpEndpointConfig (entries inc.log)).2 < 2 ^ 62 := by
  have is : keepAliveNow tcpEndpointConfig (entries inc.log) =
      (lastCall (entries inc.log) fun | .setKeepAlive on ms => some (on, ms) | _ => none).getD
        (false, tcpEndpointConfig.keepIdle) := rfl
  rw [is] at on ⊢
  revert on
  cases latest : lastCall (entries inc.log) fun | .setKeepAlive on ms => some (on, ms) | _ => none with
  | none => intro on; cases on
  | some set =>
    intro on
    obtain ⟨t, call, there, reading⟩ := Uniq.lastCall_some latest
    cases call <;> cases reading
    obtain rfl : _ = true := on
    obtain ⟨k, at_⟩ := List.mem_iff_getElem?.mp member
    have logged := Uniq.user_entry_mem (Uniq.rebuilt_call_not_mem (reads.1 nm named) at_) there
    obtain ⟨x, own, same⟩ := List.mem_map.mp ((Uniq.events_of_tl (reads.1 nm named) k inc at_ _ logged).resolve_right
      (by rintro ⟨_, _, other⟩; cases other))
    obtain ⟨-, _, _, asks, -, asked⟩ := setting_of_mem own same rfl
    cases asks
    have above : l.flatMap CallsEv.above = tookAbove tcpReading [] h := rel.kept.above
    rw [above] at asked
    exact asked_short (asked.imp_left fun call => ⟨nm, call⟩)

end TcpLayerLetGo
