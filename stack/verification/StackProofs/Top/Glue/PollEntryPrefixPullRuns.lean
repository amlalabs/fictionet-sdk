import CoreProofs.Lemmas.Loop.Admissible
import TcpLayer.Lemmas.Close.Pull
import UdpLayer.Effect.Unsendable
import StackProofs.Effect.Stack.DrainLinkUpLoop
import FictionetStack.Groups.sockets_tcp_icmp_message
import FictionetStack.Groups.sockets_udp_UdpSockets_rows
import FictionetStack.Groups.sockets_udp_UdpSockets_note_icmp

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
  unfold fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6 at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h
  rw [← Library.ok_inj h]

private theorem udp_refuse_keeps_too_big
    (mem : fictionet_layer_udp.memory.Memory UM Meta Payload UdpRows Addresses)
    {u u' : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses} {at_ : Usize}
    (h : fictionet_layer_udp.Udp.refuse mem u at_ = ok u') :
    u'.too_big = u.too_big := by
  unfold fictionet_layer_udp.Udp.refuse at h
  obtain ⟨⟨o, back⟩, _, h⟩ := Library.bind_ok_inv h
  cases o with
  | none => rw [← Library.ok_inj h]
  | some s =>
    obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h
    rw [← Library.ok_inj h]

private theorem udp_queue_failed_v6_keeps_too_big
    (mem : fictionet_layer_udp.memory.Memory UM Meta Payload UdpRows Addresses)
    {u u' : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses}
    (h : fictionet_layer_udp.Udp.queue_failed_v6 mem u = ok u') :
    u'.too_big = u.too_big := by
  unfold fictionet_layer_udp.Udp.queue_failed_v6 at h
  dsimp only at h
  split at h
  · rw [← Library.ok_inj h]
  · obtain ⟨count, _, h⟩ := Library.bind_ok_inv h
    have hloop : ∀ at_ res,
        fictionet_layer_udp.Udp.queue_failed_v6_loop mem u.rows u.turn u.chosen u.source4 u.source6
          u.addresses u.size4_max u.size6_max u.send_error u.send_error_at u.ephemeral_key
          u.ephemeral_binds u.deferred_at u.bootstrap u.too_big count at_ = ok res →
        res.2.2.2.2.2.2.2.2.2.2.2.2.2.2 = u.too_big := by
      apply fictionet_layer_udp.Udp.queue_failed_v6_loop.fixpoint_induct mem u.rows u.turn u.chosen
        u.source4 u.source6 u.addresses u.size4_max u.size6_max u.send_error u.send_error_at
        u.ephemeral_key u.ephemeral_binds u.deferred_at u.bootstrap u.too_big count
        (motive := fun loop => ∀ at_ res, loop at_ = ok res →
          res.2.2.2.2.2.2.2.2.2.2.2.2.2.2 = u.too_big)
      · exact Loop.answers_admissible1
          (fun (_ : Usize)
            (res : UdpRows × Usize × Usize × U32 × U128 × Addresses × Usize × Usize ×
              Option fictionet_interface_datagrams.SendRefusal × Usize × Array U8 32#usize ×
              U64 × U64 × fictionet_layer_udp.BootstrapMode UM ×
              Option fictionet_interface_datagrams.TooBig) =>
            res.2.2.2.2.2.2.2.2.2.2.2.2.2.2 = u.too_big)
      · intro loop ih at_ res hrun
        dsimp only at hrun
        split at hrun
        · obtain ⟨o2, _, hrun⟩ := Library.bind_ok_inv hrun
          cases o2 with
          | none =>
            obtain ⟨at1, _, hrun⟩ := Library.bind_ok_inv hrun
            exact ih at1 res hrun
          | some s =>
            obtain ⟨b, _, hrun⟩ := Library.bind_ok_inv hrun
            split at hrun
            · split at hrun
              · obtain ⟨self1, href, hrun⟩ := Library.bind_ok_inv hrun
                have htb := udp_refuse_keeps_too_big mem href
                cases Library.ok_inj hrun
                exact htb
              · obtain ⟨at1, _, hrun⟩ := Library.bind_ok_inv hrun
                exact ih at1 res hrun
            · obtain ⟨at1, _, hrun⟩ := Library.bind_ok_inv hrun
              exact ih at1 res hrun
        · cases Library.ok_inj hrun; rfl
    obtain ⟨res, hres, h⟩ := Library.bind_ok_inv h
    have htb := hloop 0#usize res hres
    cases Library.ok_inj h
    exact htb

theorem udp_drop_unfit_case
    (mem : fictionet_layer_udp.memory.Memory UM Meta Payload UdpRows Addresses)
    {u u' : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses}
    (h : fictionet_layer_udp.Udp.drop_unfit mem u = ok u') :
    u' = u ∨ ∃ at_ dropped limit,
      fictionet_layer_udp.Udp.refuse mem u at_ = ok dropped ∧
      u' = { dropped with send_error := some (.TooLarge limit), send_error_at := fictionet_layer_udp.UNFIT } := by
  let finish (res : UdpRows × Usize × Usize × U32 × U128 × Addresses × Usize × Usize ×
      Option fictionet_interface_datagrams.SendRefusal × Usize × Array U8 32#usize ×
      U64 × U64 × fictionet_layer_udp.BootstrapMode UM × Option fictionet_interface_datagrams.TooBig) :
      fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses :=
    let (a,b,c,d,e,f,g,h,i,j,k,l,m,n,o) := res
    ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o⟩
  let post := fun v => v = u ∨ ∃ at_ dropped limit,
    fictionet_layer_udp.Udp.refuse mem u at_ = ok dropped ∧
    v = { dropped with send_error := some (.TooLarge limit), send_error_at := fictionet_layer_udp.UNFIT }
  unfold fictionet_layer_udp.Udp.drop_unfit at h
  obtain ⟨count, _, h⟩ := Library.bind_ok_inv h
  have hloop : ∀ at_ res,
      fictionet_layer_udp.Udp.drop_unfit_loop mem u.rows u.turn u.chosen u.source4 u.source6
        u.addresses u.size4_max u.size6_max u.send_error u.send_error_at u.ephemeral_key
        u.ephemeral_binds u.deferred_at u.bootstrap u.too_big count at_ = ok res →
      post (finish res) := by
    apply fictionet_layer_udp.Udp.drop_unfit_loop.fixpoint_induct mem u.rows u.turn u.chosen
      u.source4 u.source6 u.addresses u.size4_max u.size6_max u.send_error u.send_error_at
      u.ephemeral_key u.ephemeral_binds u.deferred_at u.bootstrap u.too_big count
      (motive := fun loop => ∀ at_ res, loop at_ = ok res →
        post (finish res))
    · exact Loop.answers_admissible1 (fun (_ : Usize) res => post (finish res))
    · intro loop ih at_ res hrun
      dsimp only at hrun
      split at hrun
      · obtain ⟨o2, _, hrun⟩ := Library.bind_ok_inv hrun
        cases o2 with
        | none =>
          obtain ⟨at1, _, hrun⟩ := Library.bind_ok_inv hrun
          exact ih at1 res hrun
        | some s =>
          obtain ⟨b, _, hrun⟩ := Library.bind_ok_inv hrun
          split at hrun
          · obtain ⟨at1, _, hrun⟩ := Library.bind_ok_inv hrun
            exact ih at1 res hrun
          · obtain ⟨o3, _, hrun⟩ := Library.bind_ok_inv hrun
            cases o3 with
            | none =>
              obtain ⟨at1, _, hrun⟩ := Library.bind_ok_inv hrun
              exact ih at1 res hrun
            | some m =>
              obtain ⟨b1, _, hrun⟩ := Library.bind_ok_inv hrun
              split at hrun
              · obtain ⟨at1, _, hrun⟩ := Library.bind_ok_inv hrun
                exact ih at1 res hrun
              · obtain ⟨limit, _, hrun⟩ := Library.bind_ok_inv hrun
                obtain ⟨self1, href, hrun⟩ := Library.bind_ok_inv hrun
                obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
                cases Library.ok_inj hrun
                exact .inr ⟨at_, self1, _, href, rfl⟩
      · cases Library.ok_inj hrun
        exact .inl rfl
  obtain ⟨res, hres, h⟩ := Library.bind_ok_inv h
  cases Library.ok_inj h
  exact hloop 0#usize res hres

theorem udp_drop_unfit_keeps_too_big
    (mem : fictionet_layer_udp.memory.Memory UM Meta Payload UdpRows Addresses)
    {u u' : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses}
    (h : fictionet_layer_udp.Udp.drop_unfit mem u = ok u') :
    u'.too_big = u.too_big := by
  rcases udp_drop_unfit_case mem h with rfl | ⟨_, _, _, refused, rfl⟩
  · rfl
  · have kept := udp_refuse_keeps_too_big mem refused
    exact kept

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
    u'.too_big = u.too_big := by
  unfold fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6 at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  have htb := udp_queue_failed_v6_keeps_too_big mem h
  exact htb

/-- UDP pull preserves `too_big`. -/
theorem udp_pull_keeps_too_big
    (mem : fictionet_layer_udp.memory.Memory UM Meta Payload UdpRows Addresses)
    {u u' : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses} {now : U64} {p : _}
    (h : (udpLayerTakes mem).pull u now = ok (p, u')) :
    u'.too_big = u.too_big := by
  dsimp only [udpLayerTakes,
    fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple] at h
  unfold fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull at h
  cases he : u.send_error with
  | some why =>
    simp only [he] at h
    split at h
    · obtain ⟨s1, hd, h⟩ := Library.bind_ok_inv h
      obtain ⟨s2, hq, h⟩ := Library.bind_ok_inv h
      cases (Library.ok_pair_inj h).2
      have h1 := udp_drop_unfit_keeps_too_big mem hd
      have h2 := udp_queue_failed_v6_keeps_too_big mem hq
      exact h2.trans h1
    · obtain ⟨s1, hq, h⟩ := Library.bind_ok_inv h
      cases (Library.ok_pair_inj h).2
      have h1 := udp_queue_failed_v6_keeps_too_big mem hq
      exact h1
  | none =>
    simp only [he] at h
    obtain ⟨⟨self1, atOpt⟩, hsel, h⟩ := Library.bind_ok_inv h
    have htb1 : self1.too_big = u.too_big := by
      split at hsel
      · obtain ⟨_, _, hsel⟩ := Library.bind_ok_inv hsel
        cases (Library.ok_pair_inj hsel).1; rfl
      · obtain ⟨⟨_, s2⟩, hmd, hsel⟩ := Library.bind_ok_inv hsel
        cases (Library.ok_pair_inj hsel).1
        unfold fictionet_layer_udp.Udp.next_sender_maybe_deferred at hmd
        split at hmd
        · obtain ⟨s3, hcd, hmd⟩ := Library.bind_ok_inv hmd
          obtain ⟨_, _, hmd⟩ := Library.bind_ok_inv hmd
          cases (Library.ok_pair_inj hmd).2
          unfold fictionet_layer_udp.Udp.clear_deferred at hcd
          obtain ⟨_, _, hcd⟩ := Library.bind_ok_inv hcd
          obtain ⟨_, _, hcd⟩ := Library.bind_ok_inv hcd
          rw [← Library.ok_inj hcd]
        · obtain ⟨_, _, hmd⟩ := Library.bind_ok_inv hmd
          cases (Library.ok_pair_inj hmd).2; rfl
    cases atOpt with
    | none => cases (Library.ok_pair_inj h).2; exact htb1
    | some at1 =>
      obtain ⟨o, _, h⟩ := Library.bind_ok_inv h
      cases o with
      | none => cases (Library.ok_pair_inj h).2; exact htb1
      | some m =>
        obtain ⟨b, _, h⟩ := Library.bind_ok_inv h
        obtain ⟨sendable, _, h⟩ := Library.bind_ok_inv h
        split at h
        · cases (Library.ok_pair_inj h).2; exact htb1
        · cases UdpLayerSim.unsendable_to_run mem h with
          | deferred _ hdef =>
            unfold fictionet_layer_udp.Udp.deferred_chosen at hdef
            obtain ⟨_, _, hdef⟩ := Library.bind_ok_inv hdef
            split at hdef
            · obtain ⟨⟨o2, back⟩, _, hdef⟩ := Library.bind_ok_inv hdef
              obtain ⟨_, _, hdef⟩ := Library.bind_ok_inv hdef
              obtain ⟨_, _, hdef⟩ := Library.bind_ok_inv hdef
              split at hdef <;> (cases Library.ok_inj hdef; exact htb1)
            · cases Library.ok_inj hdef; exact htb1
          | checked _ hdrop _ =>
            cases hdrop with
            | kept => exact htb1
            | dropped href => exact (udp_refuse_keeps_too_big mem href).trans htb1

/-- `report_failed_v6_loop` preserves `too_big`. -/
theorem report_failed_v6_loop_keeps_too_big
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses) (now : U64) :
    ∀ (us : sockets.udp.UdpSockets UM UE Meta Payload UdpRows Addresses) (b : Bool) res,
      sockets.upper.SocketSet.report_failed_v6_loop tcp udp us b now = ok res →
      res.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = us.udp.too_big := by
  apply sockets.upper.SocketSet.report_failed_v6_loop.fixpoint_induct tcp udp now
    (motive := fun loop => ∀ us b res, loop us b = ok res →
      res.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = us.udp.too_big)
  · exact Loop.answers_admissible2
      (fun (us : sockets.udp.UdpSockets UM UE Meta Payload UdpRows Addresses) (_ : Bool)
        (res : U32 × UdpRows × Usize × Usize × U32 × U128 × Addresses × Usize × Usize ×
          Option fictionet_interface_datagrams.SendRefusal × Usize × Array U8 32#usize ×
          U64 × U64 × fictionet_layer_udp.BootstrapMode UM ×
          Option fictionet_interface_datagrams.TooBig × UE × Usize × Usize × Usize × Usize ×
          Usize × Bool) =>
        res.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = us.udp.too_big)
  · intro loop ih us b res hrun
    dsimp only at hrun
    split at hrun
    · obtain ⟨⟨p, u1⟩, hpull, hrun⟩ := Library.bind_ok_inv hrun
      have htb := udp_pull_keeps_too_big (udpMem udp) hpull
      cases p with
      | Nothing | Taken => exact (ih { us with udp := u1 } b res hrun).trans htb
      | Up report =>
        cases report with
        | IpResult o sr =>
          cases o with
          | none => exact (ih { us with udp := u1 } b res hrun).trans htb
          | some _ =>
            cases sr with
            | Sent => exact (ih { us with udp := u1 } b res hrun).trans htb
            | Refused why =>
              cases why with
              | AddressUnreachable6 =>
                obtain ⟨us1, hnote, hrun⟩ := Library.bind_ok_inv hrun
                have hu1 : us1.udp = u1 := by
                  unfold sockets.udp.UdpSockets.note_icmp at hnote
                  obtain ⟨⟨sl, aback⟩, _, hnote⟩ := Library.bind_ok_inv hnote
                  obtain ⟨⟨o, gback⟩, _, hnote⟩ := Library.bind_ok_inv hnote
                  cases o with
                  | none => cases Library.ok_inj hnote; rfl
                  | some entry =>
                    obtain ⟨b0, _, hnote⟩ := Library.bind_ok_inv hnote
                    cases b0 <;> (cases Library.ok_inj hnote; rfl)
                have hih := ih us1 true res hrun
                rw [hu1] at hih
                exact hih.trans htb
              | _ => exact (ih { us with udp := u1 } b res hrun).trans htb
        | _ => exact (ih { us with udp := u1 } b res hrun).trans htb
    · cases Library.ok_inj hrun; rfl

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

theorem pull_once_to_pull
    (mem : fictionet_layer_udp.memory.Memory UM Meta Payload UdpRows Addresses)
    {u u' : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses} {now : U64} {b : Bool}
    (h : sockets.udp.pull_once mem u now = ok (b, u')) :
    ∃ p, (udpLayerTakes mem).pull u now = ok (p, u') := by
  unfold sockets.udp.pull_once at h
  obtain ⟨⟨p, u1⟩, hpull, h⟩ := Library.bind_ok_inv h
  cases p <;> (cases (Library.ok_pair_inj h).2; exact ⟨_, hpull⟩)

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
    {s out : sockets.udp.UdpSockets UM UE Meta Payload UdpRows Addresses} {now : U64}
    (h : sockets.udp.UdpSockets.pull_all udp s now = ok out) :
    UdpPullRun (udpMem udp) now s.udp out.udp ∧ out.udp.too_big = s.udp.too_big := by
  have hsingle0 : ∀ u u', sockets.udp.UdpSockets.pull_single_loop0 udp u now = ok u' →
      UdpPullRun (udpMem udp) now u u' := by
    apply sockets.udp.UdpSockets.pull_single_loop0.fixpoint_induct udp now
      (motive := fun loop => ∀ u u', loop u = ok u' → UdpPullRun (udpMem udp) now u u')
    · exact Loop.answers_admissible1 _
    · intro loop ih u u' hrun
      obtain ⟨⟨b, u1⟩, honce, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨_, hp⟩ := pull_once_to_pull (udpMem udp) honce
      cases b with
      | false => cases Library.ok_inj hrun; exact .single hp
      | true => exact .cons hp (ih u1 u' hrun)
  have hsingle1 : ∀ u u', sockets.udp.UdpSockets.pull_single_loop1 udp u now = ok u' →
      UdpPullRun (udpMem udp) now u u' := by
    apply sockets.udp.UdpSockets.pull_single_loop1.fixpoint_induct udp now
      (motive := fun loop => ∀ u u', loop u = ok u' → UdpPullRun (udpMem udp) now u u')
    · exact Loop.answers_admissible1 _
    · intro loop ih u u' hrun
      obtain ⟨⟨b, u1⟩, honce, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨_, hp⟩ := pull_once_to_pull (udpMem udp) honce
      cases b with
      | false => cases Library.ok_inj hrun; exact .single hp
      | true => exact .cons hp (ih u1 u' hrun)
  have hsingle2 : ∀ u u', sockets.udp.UdpSockets.pull_single_loop2 udp u now = ok u' →
      UdpPullRun (udpMem udp) now u u' := by
    apply sockets.udp.UdpSockets.pull_single_loop2.fixpoint_induct udp now
      (motive := fun loop => ∀ u u', loop u = ok u' → UdpPullRun (udpMem udp) now u u')
    · exact Loop.answers_admissible1 _
    · intro loop ih u u' hrun
      obtain ⟨⟨b, u1⟩, honce, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨_, hp⟩ := pull_once_to_pull (udpMem udp) honce
      cases b with
      | false => cases Library.ok_inj hrun; exact .single hp
      | true => exact .cons hp (ih u1 u' hrun)
  have hsingle3 : ∀ u u', sockets.udp.UdpSockets.pull_single_loop3 udp u now = ok u' →
      UdpPullRun (udpMem udp) now u u' := by
    apply sockets.udp.UdpSockets.pull_single_loop3.fixpoint_induct udp now
      (motive := fun loop => ∀ u u', loop u = ok u' → UdpPullRun (udpMem udp) now u u')
    · exact Loop.answers_admissible1 _
    · intro loop ih u u' hrun
      obtain ⟨⟨b, u1⟩, honce, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨_, hp⟩ := pull_once_to_pull (udpMem udp) honce
      cases b with
      | false => cases Library.ok_inj hrun; exact .single hp
      | true => exact .cons hp (ih u1 u' hrun)
  have hsingle4 : ∀ u u', sockets.udp.UdpSockets.pull_single_loop4 udp u now = ok u' →
      UdpPullRun (udpMem udp) now u u' := by
    apply sockets.udp.UdpSockets.pull_single_loop4.fixpoint_induct udp now
      (motive := fun loop => ∀ u u', loop u = ok u' → UdpPullRun (udpMem udp) now u u')
    · exact Loop.answers_admissible1 _
    · intro loop ih u u' hrun
      obtain ⟨⟨b, u1⟩, honce, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨_, hp⟩ := pull_once_to_pull (udpMem udp) honce
      cases b with
      | false => cases Library.ok_inj hrun; exact .single hp
      | true => exact .cons hp (ih u1 u' hrun)
  have hrun : UdpPullRun (udpMem udp) now s.udp out.udp := by
    unfold sockets.udp.UdpSockets.pull_all at h
    obtain ⟨nrows, hrows, h⟩ := Library.bind_ok_inv h
    split at h
    · rename_i hone; subst hone
      unfold sockets.udp.UdpSockets.pull_single at h
      cases he : s.udp.send_error with
      | some _ =>
        simp only [he, core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨u', hl, h⟩ := Library.bind_ok_inv h; cases Library.ok_inj h; exact hsingle4 _ _ hl
      | none =>
        simp only [he, core.option.Option.is_none, Option.isNone_none, ↓reduceIte] at h
        by_cases hdef : s.udp.deferred_at = core.num.U64.MAX
        · simp only [hdef, ↓reduceIte] at h
          obtain ⟨o, hrow, h⟩ := Library.bind_ok_inv h
          cases o with
          | none =>
            obtain ⟨u', hl, h⟩ := Library.bind_ok_inv h; cases Library.ok_inj h; exact hsingle0 _ _ hl
          | some sk =>
            obtain ⟨o1, hfront, h⟩ := Library.bind_ok_inv h
            cases o1 with
            | none =>
              obtain ⟨u', hl, h⟩ := Library.bind_ok_inv h; cases Library.ok_inj h; exact hsingle1 _ _ hl
            | some head =>
              obtain ⟨b1, hsend, h⟩ := Library.bind_ok_inv h
              cases b1 with
              | true =>
                cases Library.ok_inj h
                exact .nil (UdpLayerSim.pull_sendable_single (udpMem udp) s.udp now sk head hrows hrow hfront he hdef hsend)
              | false =>
                obtain ⟨u', hl, h⟩ := Library.bind_ok_inv h; cases Library.ok_inj h; exact hsingle2 _ _ hl
        · simp only [hdef, ↓reduceIte] at h
          obtain ⟨u', hl, h⟩ := Library.bind_ok_inv h; cases Library.ok_inj h; exact hsingle3 _ _ hl
    · unfold sockets.udp.UdpSockets.pull_heads at h
      have hheads : ∀ st res,
          sockets.udp.UdpSockets.pull_heads_loop udp st now = ok res →
          UdpPullRun (udpMem udp) now st.udp
            { rows := res.2.1, turn := res.2.2.1, chosen := res.2.2.2.1,
              source4 := res.2.2.2.2.1, source6 := res.2.2.2.2.2.1,
              addresses := res.2.2.2.2.2.2.1, size4_max := res.2.2.2.2.2.2.2.1,
              size6_max := res.2.2.2.2.2.2.2.2.1, send_error := res.2.2.2.2.2.2.2.2.2.1,
              send_error_at := res.2.2.2.2.2.2.2.2.2.2.1,
              ephemeral_key := res.2.2.2.2.2.2.2.2.2.2.2.1,
              ephemeral_binds := res.2.2.2.2.2.2.2.2.2.2.2.2.1,
              deferred_at := res.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              bootstrap := res.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              too_big := res.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 } := by
        apply sockets.udp.UdpSockets.pull_heads_loop.fixpoint_induct udp now
          (motive := fun loop => ∀ st res, loop st = ok res →
            UdpPullRun (udpMem udp) now st.udp
              { rows := res.2.1, turn := res.2.2.1, chosen := res.2.2.2.1,
                source4 := res.2.2.2.2.1, source6 := res.2.2.2.2.2.1,
                addresses := res.2.2.2.2.2.2.1, size4_max := res.2.2.2.2.2.2.2.1,
                size6_max := res.2.2.2.2.2.2.2.2.1, send_error := res.2.2.2.2.2.2.2.2.2.1,
                send_error_at := res.2.2.2.2.2.2.2.2.2.2.1,
                ephemeral_key := res.2.2.2.2.2.2.2.2.2.2.2.1,
                ephemeral_binds := res.2.2.2.2.2.2.2.2.2.2.2.2.1,
                deferred_at := res.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                bootstrap := res.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                too_big := res.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 })
        · exact Loop.answers_admissible1 _
        · intro loop ih st res hloop
          obtain ⟨⟨b, u1⟩, honce, hloop⟩ := Library.bind_ok_inv hloop
          obtain ⟨_, hp⟩ := pull_once_to_pull (udpMem udp) honce
          cases b with
          | true => exact .cons hp (ih { st with udp := u1 } res hloop)
          | false =>
            change (if u1.turn = st.udp.turn then _ else _) = ok res at hloop
            split at hloop
            · cases Library.ok_inj hloop; exact .single hp
            · exact .cons hp (ih { st with udp := u1 } res hloop)
      obtain ⟨res, hloop, h⟩ := Library.bind_ok_inv h
      cases Library.ok_inj h
      exact hheads s res hloop
  exact ⟨hrun, udp_pull_run_keeps_too_big (udpMem udp) hrun⟩

/-- `Link.pull` never answers `Pulled.Taken`. -/
theorem link_pull_ne_taken {l l' : StackEffect.DrainLink} {now : U64} {p : _}
    (h : StackEffect.linkPull l now = ok (p, l')) : p ≠ .Taken := by
  unfold StackEffect.linkPull
    fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull at h
  split at h
  · cases (Library.ok_pair_inj h).1; intro hc; cases hc
  · unfold fictionet_layer_link.Link.pull_owed at h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    split at h
    · cases (Library.ok_pair_inj h).1; intro hc; cases hc
    · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨item, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      cases item with
      | Address _ | Parameters _ => cases (Library.ok_pair_inj h).1; intro hc; cases hc
      | Unreachable _ _ =>
        obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        cases (Library.ok_pair_inj h).1; intro hc; cases hc
      | Unreachable4 _ =>
        obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        cases (Library.ok_pair_inj h).1; intro hc; cases hc

#print axioms tcp_pull_nothing_reports_false
#print axioms tcp_pull_keeps_too_big
#print axioms tcp_unblocked_keeps_too_big
#print axioms tcp_failed_v6_keeps_too_big
#print axioms udp_unblocked_keeps_too_big
#print axioms udp_failed_v6_keeps_too_big
#print axioms udp_drop_unfit_case
#print axioms udp_pull_keeps_too_big
#print axioms report_failed_v6_loop_keeps_too_big
#print axioms tcp_pull_reports_fields
#print axioms tcp_pull_reports_to_run
#print axioms udp_pull_all_to_run
#print axioms link_pull_ne_taken

end StackGlue.Poll
