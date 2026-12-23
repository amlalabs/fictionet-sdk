import StackProofs.Top.Glue.PollLinkPullBranch
import StackProofs.Top.Glue.SocketUdpDrains
import CoreProofs.Lemmas.Loop.Admissible
import TcpLayer.Top.Calls.FailedV6
import TcpLayer.Lemmas.Close.Pull
import UdpLayer.Top.Pull
import StackProofs.Effect.Stack.DrainLinkUpLoop
import FictionetStack.Groups.sockets_tcp_icmp_message
import FictionetStack.Groups.sockets_udp_UdpSockets_rows
import FictionetStack.Groups.sockets_udp_UdpSockets_note_error
import FictionetStack.Groups.sockets_tcp_TcpSockets_keep_report
import FictionetStack.Groups.sockets_tcp_TcpSockets_keep_reports_loop
import FictionetStack.Groups.sockets_tcp_TcpSockets_pull_one
import FictionetStack.Groups.sockets_tcp_TcpSockets_pull_reports
import FictionetStack.Groups.sockets_udp_UdpSockets_pull_all

/-! Extract finite `Tcp.pull` / `Udp.pull` traces from succeeding typed socket
drains (`pull_reports`, `pull_all`), preserve `too_big`, and rule out
`Pulled.Taken` from `Link.pull`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {TM UM TE UE B Runs Rows Owed Meta Payload UdpRows Addresses : Type}

private abbrev tcpMem (tcp : sockets.TcpMemory TM TE B Runs Rows Owed) :=
  tcp.fictionet_layer_tcpmemoryMemoryInst
private abbrev udpMem (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses) :=
  udp.fictionet_layer_udpmemoryMemoryInst

abbrev tcpLayerTakes (mem : fictionet_layer_tcp.memory.Memory TM B Runs Rows Owed) :=
  fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple mem

abbrev udpLayerTakes (mem : fictionet_layer_udp.memory.Memory UM Meta Payload UdpRows Addresses) :=
  fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem

private theorem tcp_pull_report_loop_nothing_false
    (mem : fictionet_layer_tcp.memory.Memory TM B Runs Rows Owed) (b : Bool) (count : Usize) :
    ∀ (t : Rows) (at_ : Usize)
      (res : layer.Pulled (fictionet_interface_streams.Notice
        fictionet_interface_streams.tcp.TcpRowReport fictionet_interface_streams.tcp.TcpError) ×
        Rows × Bool),
      fictionet_layer_tcp.Tcp.pull_report_loop mem t b count at_ = ok res →
      res.1 = .Nothing → res.2.2 = false := by
  apply fictionet_layer_tcp.Tcp.pull_report_loop.fixpoint_induct mem b count
    (motive := fun loop => ∀ t at_ res, loop t at_ = ok res → res.1 = .Nothing → res.2.2 = false)
  · exact Loop.answers_admissible2
      (fun (_ : Rows) (_ : Usize)
        (out : layer.Pulled (fictionet_interface_streams.Notice
          fictionet_interface_streams.tcp.TcpRowReport fictionet_interface_streams.tcp.TcpError) ×
          Rows × Bool) =>
        out.1 = .Nothing → out.2.2 = false)
  · intro loop ih t at_ res hrun hnothing
    dsimp only at hrun
    split at hrun
    · obtain ⟨⟨o, back⟩, _, hrun⟩ := Library.bind_ok_inv hrun
      cases o with
      | none =>
        obtain ⟨at1, _, hrun⟩ := Library.bind_ok_inv hrun
        exact ih (back none) at1 res hrun hnothing
      | some row =>
        change (if row.reports.pending = true then _ else _) = ok res at hrun
        split at hrun
        · obtain ⟨⟨o1, c⟩, _, hrun⟩ := Library.bind_ok_inv hrun
          cases o1 with
          | none =>
            obtain ⟨at1, _, hrun⟩ := Library.bind_ok_inv hrun
            exact ih (back (some c)) at1 res hrun hnothing
          | some _ =>
            obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
            cases Library.ok_inj hrun
            cases hnothing
        · obtain ⟨at1, _, hrun⟩ := Library.bind_ok_inv hrun
          exact ih (back (some row)) at1 res hrun hnothing
    · cases Library.ok_inj hrun
      rfl

/-- An empty TCP pull always leaves `reports_owed = false`. -/
theorem tcp_pull_nothing_reports_false
    (mem : fictionet_layer_tcp.memory.Memory TM B Runs Rows Owed)
    {s next : fictionet_layer_tcp.Tcp TM B Runs Rows Owed} {now : U64}
    (h : (tcpLayerTakes mem).pull s now = ok (.Nothing, next)) :
    next.reports_owed = false := by
  dsimp only [tcpLayerTakes] at h
  rw [TcpLayerTopClosePull.takes_pull_spec] at h
  cases hro : s.reports_owed with
  | false =>
    simp only [hro, Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
    rw [← h.2, hro]
  | true =>
    simp only [hro, ↓reduceIte] at h
    unfold fictionet_layer_tcp.Tcp.pull_report at h
    obtain ⟨count, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨⟨p, t', b'⟩, hloop, h⟩ := Library.bind_ok_inv h
    obtain ⟨hp, hnext⟩ := Library.ok_pair_inj h
    subst hp; subst next
    exact tcp_pull_report_loop_nothing_false mem _ count _ _ (_, _, _) hloop rfl

/-- TCP pull preserves `too_big`. -/
theorem tcp_pull_keeps_too_big
    (mem : fictionet_layer_tcp.memory.Memory TM B Runs Rows Owed)
    {s next : fictionet_layer_tcp.Tcp TM B Runs Rows Owed} {now : U64} {p : _}
    (h : (tcpLayerTakes mem).pull s now = ok (p, next)) :
    next.too_big = s.too_big := by
  dsimp only [tcpLayerTakes] at h
  rw [TcpLayerTopClosePull.takes_pull_spec] at h
  cases hro : s.reports_owed with
  | false =>
    simp only [hro, Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
    rw [← h.2]
  | true =>
    simp only [hro, ↓reduceIte] at h
    unfold fictionet_layer_tcp.Tcp.pull_report at h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨⟨_, _, _⟩, _, h⟩ := Library.bind_ok_inv h
    rw [← (Library.ok_pair_inj h).2]
    split <;> rfl

/-- Unblocking TCP keeps pending reports and size notifications. -/
theorem tcp_unblocked_reports
    (mem : fictionet_layer_tcp.memory.Memory TM B Runs Rows Owed)
    {s next : fictionet_layer_tcp.Tcp TM B Runs Rows Owed}
    (h : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
      mem s = ok next) :
    next.too_big = s.too_big ∧ next.reports_owed = s.reports_owed := by
  unfold fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked at h
  split at h
  · unfold fictionet_layer_tcp.Tcp.clear_deferred at h
    obtain ⟨i, _, h⟩ := Library.bind_ok_inv h
    split at h
    · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      rw [← Library.ok_inj h]
      exact ⟨rfl, rfl⟩
    · rw [← Library.ok_inj h]
      exact ⟨rfl, rfl⟩
  · rw [← Library.ok_inj h]
    exact ⟨rfl, rfl⟩

theorem tcp_unblocked_keeps_too_big
    (mem : fictionet_layer_tcp.memory.Memory TM B Runs Rows Owed)
    {s next : fictionet_layer_tcp.Tcp TM B Runs Rows Owed}
    (h : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
      mem s = ok next) :
    next.too_big = s.too_big := by
  exact (tcp_unblocked_reports mem h).1

/-- TCP `failed_v6` preserves `too_big`. -/
theorem tcp_failed_v6_keeps_too_big
    (mem : fictionet_layer_tcp.memory.Memory TM B Runs Rows Owed)
    {s next : fictionet_layer_tcp.Tcp TM B Runs Rows Owed} {now hop : U64}
    (h : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6
      mem s now hop = ok next) :
    next.too_big = s.too_big := by
  rw [(TcpLayerTop.failed_v6_frame h).1]

/-- UDP `unblocked` preserves `too_big`. -/
theorem udp_unblocked_keeps_too_big
    (mem : fictionet_layer_udp.memory.Memory UM Meta Payload UdpRows Addresses)
    {u u' : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses}
    (h : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
      mem u = ok u') :
    u'.too_big = u.too_big := by
  unfold fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked at h
  split at h
  · unfold fictionet_layer_udp.Udp.clear_deferred at h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    rw [← Library.ok_inj h]
  · rw [← Library.ok_inj h]

/-- UDP `failed_v6` preserves `too_big`. -/
theorem udp_failed_v6_keeps_too_big
    (mem : fictionet_layer_udp.memory.Memory UM Meta Payload UdpRows Addresses)
    {u u' : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses} {now hop : U64}
    (h : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6
      mem u now hop = ok u') :
    u'.too_big = u.too_big :=
  (UdpLayerTop.udp_failed_v6_keeps_host mem h).tooBig

/-- UDP pull preserves `too_big`. -/
theorem udp_pull_keeps_too_big
    (mem : fictionet_layer_udp.memory.Memory UM Meta Payload UdpRows Addresses)
    {u u' : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses} {now : U64} {p : _}
    (h : (udpLayerTakes mem).pull u now = ok (p, u')) :
    u'.too_big = u.too_big :=
  (UdpLayerTop.udp_pull_keeps_host mem h).tooBig

/-- Finite sequence of TCP pulls ending at an empty pull. -/
inductive TcpPullRun (mem : fictionet_layer_tcp.memory.Memory TM B Runs Rows Owed) (now : U64) :
    fictionet_layer_tcp.Tcp TM B Runs Rows Owed →
    fictionet_layer_tcp.Tcp TM B Runs Rows Owed → Prop where
  | stop {s next : fictionet_layer_tcp.Tcp TM B Runs Rows Owed}
      (empty : (tcpLayerTakes mem).pull s now = ok (.Nothing, next)) :
      TcpPullRun mem now s next
  | step {s mid out : fictionet_layer_tcp.Tcp TM B Runs Rows Owed} {p : _}
      (nonEmpty : p ≠ .Nothing)
      (pull : (tcpLayerTakes mem).pull s now = ok (p, mid))
      (rest : TcpPullRun mem now mid out) :
      TcpPullRun mem now s out

private theorem tcp_pull_one_step
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    {s s' : sockets.tcp.TcpSockets TM TE B Runs Rows Owed} {now : U64} {b : Bool}
    (h : sockets.tcp.TcpSockets.pull_one tcp s now = ok (b, s')) :
    ∃ p, (tcpLayerTakes (tcpMem tcp)).pull s.host now = ok (p, s'.host) ∧
      (b = false ↔ p = .Nothing) ∧ s'.due_at = s.due_at := by
  unfold sockets.tcp.TcpSockets.pull_one at h
  obtain ⟨⟨p, t⟩, hpull, h⟩ := Library.bind_ok_inv h
  cases p with
  | Nothing =>
    obtain ⟨hb, hs⟩ := Library.ok_pair_inj h; subst hb; subst hs
    exact ⟨.Nothing, hpull, ⟨fun _ => rfl, fun _ => rfl⟩, rfl⟩
  | Taken =>
    obtain ⟨hb, hs⟩ := Library.ok_pair_inj h; subst hb; subst hs
    exact ⟨.Taken, hpull, by simp, rfl⟩
  | Up notice =>
    cases notice with
    | Readable _ | Refused _ =>
      obtain ⟨hb, hs⟩ := Library.ok_pair_inj h; subst hb; subst hs
      exact ⟨.Up _, hpull, by simp, rfl⟩
    | Report trr =>
      obtain ⟨s1, hkeep, h⟩ := Library.bind_ok_inv h
      obtain ⟨hb, hs⟩ := Library.ok_pair_inj h; subst hb; subst hs
      have hhost : s1.host = t ∧ s1.due_at = s.due_at := by
        unfold sockets.tcp.TcpSockets.keep_report at hkeep
        obtain ⟨⟨sl, aback⟩, _, hkeep⟩ := Library.bind_ok_inv hkeep
        obtain ⟨⟨o, gback⟩, _, hkeep⟩ := Library.bind_ok_inv hkeep
        cases o with
        | none => cases Library.ok_inj hkeep; exact ⟨rfl, rfl⟩
        | some entry =>
          obtain ⟨b0, _, hkeep⟩ := Library.bind_ok_inv hkeep
          cases b0 with
          | false => cases Library.ok_inj hkeep; exact ⟨rfl, rfl⟩
          | true =>
            cases htrr : trr.report with
            | Icmp _ _ _ | Abandoned _ =>
              rw [htrr] at hkeep
              obtain ⟨_, _, hkeep⟩ := Library.bind_ok_inv hkeep
              cases Library.ok_inj hkeep; exact ⟨rfl, rfl⟩
            | _ =>
              rw [htrr] at hkeep
              cases Library.ok_inj hkeep; exact ⟨rfl, rfl⟩
      exact ⟨.Up (.Report trr), by rwa [hhost.1], by simp, hhost.2⟩

theorem tcp_pull_reports_fields
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    {s out : sockets.tcp.TcpSockets TM TE B Runs Rows Owed} {now : U64} {pulled : Bool}
    (h : sockets.tcp.TcpSockets.pull_reports tcp s now = ok (pulled, out)) :
    TcpPullRun (tcpMem tcp) now s.host out.host ∧
      out.host.reports_owed = false ∧ out.host.too_big = s.host.too_big ∧
      out.due_at = s.due_at := by
  have hkeep : ∀ st st',
      sockets.tcp.TcpSockets.keep_reports_loop tcp st now = ok st' →
      TcpPullRun (tcpMem tcp) now st.host st'.host ∧
        st'.host.reports_owed = false ∧ st'.host.too_big = st.host.too_big ∧ st'.due_at = st.due_at := by
    apply sockets.tcp.TcpSockets.keep_reports_loop.fixpoint_induct tcp now
      (motive := fun loop => ∀ st st', loop st = ok st' →
        TcpPullRun (tcpMem tcp) now st.host st'.host ∧
          st'.host.reports_owed = false ∧ st'.host.too_big = st.host.too_big ∧ st'.due_at = st.due_at)
    · exact Loop.answers_admissible1 _
    · intro loop ih st st' hrun
      obtain ⟨⟨b, st1⟩, hone, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨p, hpull, hb, due⟩ := tcp_pull_one_step tcp hone
      have htb := tcp_pull_keeps_too_big (tcpMem tcp) hpull
      cases b with
      | false =>
        cases Library.ok_inj hrun
        have hp : p = .Nothing := hb.mp rfl
        subst hp
        exact ⟨.stop hpull, tcp_pull_nothing_reports_false (tcpMem tcp) hpull, htb, due⟩
      | true =>
        have hne : p ≠ .Nothing := fun hp => by have := hb.mpr hp; cases this
        obtain ⟨htail, hro, htb2, due2⟩ := ih st1 st' hrun
        exact ⟨.step hne hpull htail, hro, htb2.trans htb, due2.trans due⟩
  unfold sockets.tcp.TcpSockets.pull_reports at h
  obtain ⟨⟨b, s1⟩, hone, h⟩ := Library.bind_ok_inv h
  obtain ⟨p, hpull, hb, due⟩ := tcp_pull_one_step tcp hone
  have htb := tcp_pull_keeps_too_big (tcpMem tcp) hpull
  cases b with
  | false =>
    cases (Library.ok_pair_inj h).2
    have hp : p = .Nothing := hb.mp rfl
    subst hp
    exact ⟨.stop hpull, tcp_pull_nothing_reports_false (tcpMem tcp) hpull, htb, due⟩
  | true =>
    have hne : p ≠ .Nothing := fun hp => by have := hb.mpr hp; cases this
    obtain ⟨s2, hloop, h⟩ := Library.bind_ok_inv h
    cases (Library.ok_pair_inj h).2
    obtain ⟨htail, hro, htb2, due2⟩ := hkeep s1 out hloop
    exact ⟨.step hne hpull htail, hro, htb2.trans htb, due2.trans due⟩

/-- Any succeeding `TcpSockets.pull_reports` yields a `TcpPullRun` ending with
`reports_owed = false` and unchanged `too_big`. -/
theorem tcp_pull_reports_to_run
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    {s out : sockets.tcp.TcpSockets TM TE B Runs Rows Owed} {now : U64} {pulled : Bool}
    (h : sockets.tcp.TcpSockets.pull_reports tcp s now = ok (pulled, out)) :
    TcpPullRun (tcpMem tcp) now s.host out.host ∧
      out.host.reports_owed = false ∧ out.host.too_big = s.host.too_big := by
  obtain ⟨steps, final, kept, _⟩ := tcp_pull_reports_fields tcp h
  exact ⟨steps, final, kept⟩

/-- Finite sequence of UDP pulls (possibly 0 steps on the sendable single-row fast path). -/
inductive UdpPullRun (mem : fictionet_layer_udp.memory.Memory UM Meta Payload UdpRows Addresses)
    (now : U64) :
    fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses →
    fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses → Prop where
  | nil {u : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses}
      (idle : (udpLayerTakes mem).pull u now = ok (.Nothing, u)) :
      UdpPullRun mem now u u
  | single {u u' : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses} {p : _}
      (pull : (udpLayerTakes mem).pull u now = ok (p, u')) :
      UdpPullRun mem now u u'
  | cons {u mid out : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses} {p : _}
      (pull : (udpLayerTakes mem).pull u now = ok (p, mid))
      (rest : UdpPullRun mem now mid out) :
      UdpPullRun mem now u out

/-- One pull of the set is one pull of UDP. -/
theorem pull_once_to_pull (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    {s s' : sockets.udp.UdpSockets UM UE Meta Payload UdpRows Addresses} {now : U64} {b : Bool}
    (h : sockets.udp.UdpSockets.pull_once udp s now = ok (b, s')) :
    ∃ p, (udpLayerTakes (udpMem udp)).pull s.udp now = ok (p, s'.udp) :=
  let ⟨p, pull, _⟩ := pull_once_inv h; ⟨p, pull⟩

private theorem udp_pull_run_keeps_too_big
    (mem : fictionet_layer_udp.memory.Memory UM Meta Payload UdpRows Addresses)
    {u out : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses} {now : U64}
    (run : UdpPullRun mem now u out) :
    out.too_big = u.too_big := by
  induction run with
  | nil _ => rfl
  | single hp => exact udp_pull_keeps_too_big mem hp
  | cons hp _ ih => exact ih.trans (udp_pull_keeps_too_big mem hp)

/-- Any succeeding `UdpSockets.pull_all` yields a `UdpPullRun` preserving `too_big`. -/
theorem udp_pull_all_to_run
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    {s out : sockets.udp.UdpSockets UM UE Meta Payload UdpRows Addresses} {now : U64} {handed : Bool}
    (h : sockets.udp.UdpSockets.pull_all udp s now = ok (handed, out)) :
    UdpPullRun (udpMem udp) now s.udp out.udp ∧ out.udp.too_big = s.udp.too_big := by
  obtain ⟨_, -, taken⟩ := StackEffect.udpSockets_pull_all_taken h
  have hrun : UdpPullRun (udpMem udp) now s.udp out.udp := by
    clear h
    generalize false = had at taken
    induction taken with
    | last once _ => exact .single (pull_once_to_pull udp once).choose_spec
    | up once _ ih => exact .cons (pull_once_to_pull udp once).choose_spec ih
    | passed once _ _ _ ih => exact .cons (pull_once_to_pull udp once).choose_spec ih
  exact ⟨hrun, udp_pull_run_keeps_too_big (udpMem udp) hrun⟩

#print axioms tcp_pull_nothing_reports_false
#print axioms tcp_pull_keeps_too_big
#print axioms tcp_unblocked_keeps_too_big
#print axioms tcp_failed_v6_keeps_too_big
#print axioms udp_unblocked_keeps_too_big
#print axioms udp_failed_v6_keeps_too_big
#print axioms udp_pull_keeps_too_big
#print axioms tcp_pull_reports_fields
#print axioms tcp_pull_reports_to_run
#print axioms udp_pull_all_to_run
#print axioms link_pull_ne_taken

end StackGlue.Poll
