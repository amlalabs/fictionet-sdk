import RfcFormTcpReading
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Cookie.Tag

/-! # The times of the host's events in a log of its own events -/

open Aeneas Aeneas.Std Result
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopHandshakeHostSpecs

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- An event of the host in a log of its own events has the time of one of them. -/
theorem mem_toHostLog_of_own_time {recvCap : Nat → Usize} {key : Std.Array U8 32#usize}
    {tail : List (CallsEv Msg)}
    (hown : ∀ e ∈ tail, (tcpHostForm recvCap deviceMtu key (tcpCookieTags cookieKey)).Own e)
    {b : HostEv Msg} (hb : b ∈ toHostLog tail) {tb : Nat} (htb : b.time = some tb) :
    ∃ ce ∈ tail, ce.time = some tb := by
  induction tail with
  | nil => simp [toHostLog] at hb
  | cons e rest ih =>
    have he_own : (tcpHostForm recvCap deviceMtu key (tcpCookieTags cookieKey)).Own e := hown e List.mem_cons_self
    have hrest_own : ∀ x ∈ rest, (tcpHostForm recvCap deviceMtu key (tcpCookieTags cookieKey)).Own x :=
      fun x hx => hown x (List.mem_cons_of_mem _ hx)
    cases e with
    | host he' =>
      simp only [toHostLog, List.mem_cons] at hb
      rcases hb with rfl | hmem
      · exact ⟨.host b, List.mem_cons_self, htb⟩
      · obtain ⟨ce, hce, htce⟩ := ih hrest_own hmem
        exact ⟨ce, List.mem_cons_of_mem _ hce, htce⟩
    | queueReport nm tr r =>
      simp only [toHostLog, List.mem_cons] at hb
      rcases hb with rfl | hmem
      · exact ⟨.queueReport nm tr r, List.mem_cons_self, by exact htb⟩
      · obtain ⟨ce, hce, htce⟩ := ih hrest_own hmem
        exact ⟨ce, List.mem_cons_of_mem _ hce, htce⟩
    | negativeAdvice nm p tr =>
      simp only [toHostLog, List.mem_cons] at hb
      rcases hb with rfl | hmem
      · exact ⟨.negativeAdvice nm p tr, List.mem_cons_self, by exact htb⟩
      · obtain ⟨ce, hce, htce⟩ := ih hrest_own hmem
        exact ⟨ce, List.mem_cons_of_mem _ hce, htce⟩
    | keepAliveAbortOwe t0 nm0 p tx0 more =>
      simp only [toHostLog, List.mem_cons] at hb
      rcases hb with rfl | rfl | rfl | hmem
      · refine ⟨.keepAliveAbortOwe t0 nm0 p tx0 more, List.mem_cons_self, ?_⟩
        change (some t0 : Option Nat) = some tb at htb; exact htb
      · refine ⟨.keepAliveAbortOwe t0 nm0 p tx0 more, List.mem_cons_self, ?_⟩
        change (some t0 : Option Nat) = some tb at htb; exact htb
      · refine ⟨.keepAliveAbortOwe t0 nm0 p tx0 more, List.mem_cons_self, ?_⟩
        change (some t0 : Option Nat) = some tb at htb; exact htb
      · obtain ⟨ce, hce, htce⟩ := ih hrest_own hmem
        exact ⟨ce, List.mem_cons_of_mem _ hce, htce⟩
    | flushAbort _ _ | sendReply _ _ _ _ _ | sendConnReply _ _ _ _ _ | deferred _ _ | pullReport _ _ _ | clockTick _
    | droppedReply _ | resolution _ =>
      simp only [toHostLog] at hb
      obtain ⟨ce, hce, htce⟩ := ih hrest_own hb
      exact ⟨ce, List.mem_cons_of_mem _ hce, htce⟩
    | closedOwe _ _ _ _ => exact False.elim (by cases he_own.1)
    | cookieOwe _ _ _ _ _ => exact False.elim (by cases he_own.1)
    | listenOwe _ _ _ _ _ => exact False.elim (by cases he_own.1)
    | connRstOwe _ _ _ _ _ _ _ => exact False.elim (by cases he_own.1)
    | unsentReply _ _ _ _ _ _ => exact False.elim (by cases he_own.1)
    | unsentConnReply _ _ _ _ _ _ => exact False.elim (by cases he_own.1)
    | unsentSeg _ _ _ _ _ _ => exact False.elim (by cases he_own.1)
    | pathLimited _ _ _ _ _ _ => exact False.elim (by cases he_own.1)
    | unmatchedIcmp _ _ => exact False.elim (by cases he_own.1)
    | unmatchedPath _ _ _ _ _ => exact False.elim (by cases he_own.1)
    | abortOwe _ _ _ _ _ | release _ _ _ => exact False.elim (by cases he_own.2)
    | hostRefused _ _ _ => exact False.elim (by cases he_own.2)
    | localSetting _ _ => exact False.elim (by cases he_own.2)
    | upperRefusal _ => exact False.elim (by cases he_own.2)

end TcpLayerTopHandshakeHostSpecs
