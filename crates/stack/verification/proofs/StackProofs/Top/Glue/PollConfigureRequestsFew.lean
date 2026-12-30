import LinkLayer.Top.AssignedKept
import StackProofs.Top.Glue.PollConfigureGivenLog

/-! # A configuration makes at most twelve requests of Link about IPv6 addresses

It withdraws only addresses that Link held, at most four, and installs each address of its list once, at most eight. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open LinkLayerForm LinkLayerState

set_option autoImplicit false

namespace StackGlue.Poll

variable {lm : _root_.Link.Calls.LinkMemory} {im : IpMemory}

private def ConfigureLinkCall.isRequest : ConfigureLinkCall → Bool
  | .request _ => true
  | _ => false

/-- A call logs one request when it is one, and none otherwise. -/
private theorem ConfigureLinkCall.LogChunk.requests {places time : Nat} {call : ConfigureLinkCall} {events : List LinkConfigEv}
    (chunk : call.LogChunk places time events) : events.countP (·.request6.isSome) = if call.isRequest then 1 else 0 := by
  obtain ⟨start, setting, forgot, rfl, logs, starts, -, forgets, -⟩ := chunk
  have began : (start.map LinkConfigEv.normal).countP (·.request6.isSome) = 0 := List.countP_eq_zero.mpr fun e here => by
    obtain ⟨own, there, rfl⟩ := List.mem_map.mp here
    rcases starts own there with rfl | ⟨_, _, rfl⟩ <;> nofun
  have ended : forgot.countP (·.request6.isSome) = 0 := List.countP_eq_zero.mpr fun e here => by
    obtain ⟨_, _, rfl⟩ := forgets e here
    nofun
  rw [List.countP_append, List.countP_cons, began, ended]
  cases call with
  | request => obtain ⟨_, _, rfl⟩ := logs; rfl
  | _ => obtain rfl := logs; rfl

private theorem ConfigurationLogged.requests {cfg : _root_.Link.Calls.Config} {prior events : List LinkConfigEv} {time : Nat}
    {before : stackOn! lm im} {calls : List ConfigureLinkCall} (logged : ConfigurationLogged cfg prior time before calls events) :
    events.countP (·.request6.isSome) = calls.countP (·.isRequest) := by
  obtain ⟨own, asked, just, rfl, logs, -⟩ := logged
  have passed : (own.map LinkConfigEv.normal).countP (·.request6.isSome) = 0 := List.countP_eq_zero.mpr fun e here => by
    obtain ⟨own, there, rfl⟩ := List.mem_map.mp here
    rcases just own there with rfl | ⟨_, _, rfl⟩ <;> nofun
  rw [List.countP_append, passed, Nat.zero_add]
  clear just passed
  induction logs with
  | nil => rfl
  | cons chunk _ ih => rw [List.flatten_cons, List.countP_append, chunk.requests, ih, List.countP_cons, Nat.add_comm]

private theorem ConfigureInstalls.few {addrs6 : Array Cidr6 8#usize} {now : U64} {len6 j : Usize} {link out : lm.State}
    {added : List U128} (calls : ConfigureInstalls addrs6 now len6 link j added out) : added.length ≤ 8 - j.val := by
  induction calls with
  | done => exact Nat.zero_le _
  | held _ _ _ _ step _ ih => have := Library.add_val step; simp at this; omega
  | installed _ read _ _ step _ ih =>
    have next := Library.add_val step
    have inside := (List.getElem?_eq_some_iff.mp (index_usize_read read)).1
    simp at next inside
    rw [List.length_cons]
    omega

/-- **The requests of a configuration** are twelve at most. -/
theorem ConfigurationAdds.few_requests6 {cfg : _root_.Link.Calls.Config} {prior link : List LinkConfigEv} {time : Nat}
    {before after : stackOn! lm im} {requested : iface.Addressing} {accepted : Bool} {ip : List IpLayerTop.IpNativeRoutedEv}
    (adds : ConfigurationAdds cfg prior time before after requested accepted link ip)
    (called : LinkLayerTop.LinkCalled .DEFAULT False before.link) : link.countP (·.request6.isSome) ≤ 12 := by
  cases accepted with
  | false => obtain ⟨rfl, -⟩ := adds; exact Nat.zero_le _
  | true =>
    obtain ⟨-, _, ⟨stages, gone4, added4, gone, added, -, calls, rfl⟩, logged⟩ := adds
    have new := calls.installs.few.trans (Nat.sub_le ..)
    obtain ⟨-, left, -⟩ := calls.returned_rows called.own_len called.own_distinct
    have old : gone.length ≤ 4 := by
      rw [left, List.length_map]
      refine (List.length_filter_le ..).trans ((List.length_take_le ..).trans called.own_len)
    have counted : (stages.linkCallList gone4 added4 gone added).countP (·.isRequest) = gone.length + added.length := by
      unfold NativeStackConfigureStages.linkCallList
      split <;> simp [List.countP_map, Function.comp_def, ConfigureLinkCall.isRequest]
    rw [logged.requests, counted]
    omega

#print axioms ConfigurationAdds.few_requests6

end StackGlue.Poll
