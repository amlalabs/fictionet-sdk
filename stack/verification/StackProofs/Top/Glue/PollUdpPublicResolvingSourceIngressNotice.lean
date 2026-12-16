import StackProofs.Top.Glue.PollUdpPublicResolvingSourceIngressSocket
import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingPublicIngressNotice

/-! # The native lower-link notice loop on the public history

Every step is proved here but one: what the socket layer's `failed_v6` does for a
lookup IP gave up. `PublicSourceFailedLaw` asks for that one call. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec StackEffect

set_option autoImplicit false

namespace StackGlue.Poll

/-- `final` adds to `history` at the end, in both logs. -/
def PublicSourceHistory.Grows (history final : PublicSourceHistory) : Prop :=
  ∃ (ordinary : List RetainedUdpEvent) (log : PublicUdpLog), final.ordinary = history.ordinary ++ ordinary ∧
    final.log = history.log ++ log

theorem PublicSourceHistory.Grows.refl (history : PublicSourceHistory) : history.Grows history :=
  ⟨[], [], (List.append_nil _).symm, (List.append_nil _).symm⟩

theorem PublicSourceHistory.Grows.trans {first second third : PublicSourceHistory} (left : first.Grows second)
    (right : second.Grows third) : first.Grows third := by
  obtain ⟨events, log, run, logged⟩ := left
  obtain ⟨more, later, run', logged'⟩ := right
  exact ⟨events ++ more, log ++ later, by rw [run', run, List.append_assoc], by
    rw [logged', logged, List.append_assoc]⟩

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
variable (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
variable (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize)

/-- What one native `failed_v6` for the lookup `token` does to the history. `Failed`
is its receipt. -/
def PublicSourceFailedLaw
    (Failed : U64 → U64 → PublicSourceHistory → Socks → PublicSourceHistory → Socks → Prop) : Prop :=
  ∀ {now token : U64} {history : PublicSourceHistory} {before after : Socks},
    history.OnRows udp c₀ facts₀ n before → (socketUpper tcp udp).failed_v6 before now token = ok after →
    ∃ final, Failed now token history before final after ∧ final.OnRows udp c₀ facts₀ n after ∧ history.Grows final

/-- The loop step by step: the Link and IP states and the sockets with their
history. -/
inductive PublicSourceNotices
    (Failed : U64 → U64 → PublicSourceHistory → Socks → PublicSourceHistory → Socks → Prop) (now : U64) :
    DrainLink → DrainIp R MB → PublicSourceHistory → Socks → DrainLink → DrainIp R MB → PublicSourceHistory →
    Socks → Prop
  /-- Link has nothing more to hand up. -/
  | stop {link link' : DrainLink} {ip : DrainIp R MB} {history : PublicSourceHistory} {set : Socks}
      (pull : linkPull link now = ok (.Nothing, link')) (at_ : history.OnRows udp c₀ facts₀ n set) :
      PublicSourceNotices Failed now link ip history set link' ip history set
  /-- Link took a step, and UDP may try its queues again. -/
  | taken {link next link' : DrainLink} {ip ip' : DrainIp R MB} {history history' : PublicSourceHistory}
      {before after last : Socks}
      (pull : linkPull link now = ok (.Taken, next)) (unblocked : (socketUpper tcp udp).unblocked before = ok after)
      (same_ : PublicSourceIngress udp c₀ facts₀ n history before after [] [] [])
      (rest : PublicSourceNotices Failed now next ip history after link' ip' history' last) :
      PublicSourceNotices Failed now link ip history before link' ip' history' last
  /-- A notice that failed no lookup a transport waits for. -/
  | notice {link next link' : DrainLink} {ip told asked ip' : DrainIp R MB} {history history' : PublicSourceHistory}
      {before after last : Socks}
      {packet : fictionet_interface_packets.ToIp (Slice U8)}
      (pull : linkPull link now = ok (.Up packet, next))
      (done : deliver_link_up_notice ip now packet = ok (true, told))
      (none_ : takeResolutionFailure told = ok (none, asked))
      (unblocked : (socketUpper tcp udp).unblocked before = ok after)
      (same_ : PublicSourceIngress udp c₀ facts₀ n history before after [] [] [])
      (rest : PublicSourceNotices Failed now next asked history after link' ip' history' last) :
      PublicSourceNotices Failed now link ip history before link' ip' history' last
  /-- A notice with which IP gave up the lookup `token`. -/
  | failed {link next link' : DrainLink} {ip told asked ip' : DrainIp R MB}
      {history middle history' : PublicSourceHistory} {before refused after last : Socks}
      {packet : fictionet_interface_packets.ToIp (Slice U8)}
      {token : U64} (pull : linkPull link now = ok (.Up packet, next))
      (done : deliver_link_up_notice ip now packet = ok (true, told))
      (gaveUp : takeResolutionFailure told = ok (some token, asked))
      (native : (socketUpper tcp udp).failed_v6 before now token = ok refused)
      (fails : Failed now token history before middle refused)
      (unblocked : (socketUpper tcp udp).unblocked refused = ok after)
      (same_ : PublicSourceIngress udp c₀ facts₀ n middle refused after [] [] [])
      (rest : PublicSourceNotices Failed now next asked middle after link' ip' history' last) :
      PublicSourceNotices Failed now link ip history before link' ip' history' last

variable {c₀ facts₀ n}

/-- The literal `Stack.drain_link_up`. -/
theorem publicSource_drain_link_up_steps
    {Failed : U64 → U64 → PublicSourceHistory → Socks → PublicSourceHistory → Socks → Prop}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (failures : PublicSourceFailedLaw tcp udp c₀ facts₀ n Failed)
    {history : PublicSourceHistory} {before after : Socks} {start final : Stack R MB}
    (initial : history.OnRows udp c₀ facts₀ n before)
    (run : Stack.drain_link_up (socketUpper tcp udp) start before = ok (final, after)) :
    ∃ link ip history', PublicSourceNotices tcp udp c₀ facts₀ n Failed start.last_now start.link start.ip history
        before link ip history' after ∧
      Stack.sync_link_due { start with link := link, ip := ip } = ok final ∧
      history'.OnRows udp c₀ facts₀ n after ∧ history.Grows history' := by
  unfold Stack.drain_link_up at run
  obtain ⟨⟨link, ip, last⟩, actual, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, settled, run⟩ := Library.bind_ok_inv run
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
  have native := (drain_link_up_loop_iff (socketUpper tcp udp) start.link start.ip before
    start.last_now (link, ip, last)).mp actual
  have fold : ∀ {link : DrainLink} {ip : DrainIp R MB} {set : Socks} {result : DrainLink × DrainIp R MB × Socks},
      DrainRun (socketUpper tcp udp) start.last_now link ip set result →
      ∀ {history : PublicSourceHistory}, history.OnRows udp c₀ facts₀ n set →
      ∃ history', PublicSourceNotices tcp udp c₀ facts₀ n Failed start.last_now link ip history set
        result.1 result.2.1 history' result.2.2 ∧ history'.OnRows udp c₀ facts₀ n result.2.2 ∧
        history.Grows history' := by
    intro _ _ _ _ native
    induction native with
    | stop pull => exact fun at_ => ⟨_, .stop pull at_, at_, .refl _⟩
    | taken pull unblocked _ ih =>
      intro history at_
      have step := publicSource_socket_unblocked tcp udp storage entries at_ unblocked
      have next := step.at_
      rw [history.ingress_nothing] at next
      obtain ⟨_, rest, final, grows⟩ := ih next
      exact ⟨_, .taken pull unblocked step rest, final, grows⟩
    | @up _ _ _ _ _ _ _ _ _ failure _ pull done read handed unblocked _ ih =>
      intro history at_
      cases failure with
      | none =>
        obtain rfl := Library.ok_inj handed
        have step := publicSource_socket_unblocked tcp udp storage entries at_ unblocked
        have next := step.at_
        rw [history.ingress_nothing] at next
        obtain ⟨_, rest, final, grows⟩ := ih next
        exact ⟨_, .notice pull done read unblocked step rest, final, grows⟩
      | some token =>
        obtain ⟨middle, fails, at_', more⟩ := failures at_ handed
        have step := publicSource_socket_unblocked tcp udp storage entries at_' unblocked
        have next := step.at_
        rw [middle.ingress_nothing] at next
        obtain ⟨_, rest, final, grows⟩ := ih next
        exact ⟨_, .failed pull done read handed fails unblocked step rest, final, more.trans grows⟩
  obtain ⟨history', steps, final, grows⟩ := fold native initial
  exact ⟨link, ip, history', steps, settled, final, grows⟩

#print axioms publicSource_drain_link_up_steps

end StackGlue.Poll
