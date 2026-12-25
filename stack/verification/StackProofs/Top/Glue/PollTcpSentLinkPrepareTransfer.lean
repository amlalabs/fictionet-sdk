import StackProofs.Top.Glue.PollTcpSentLinkSending6Fields
import LinkLayer.Top.Deps.SolicitAtInv
import LinkLayer.Top.Deps.NdReady
import LinkLayer.Lemmas.Nd.NowRs

/-! Direct transfer of same-tick `Link.prepare = ok (none, ·)` across
`LinkQuietFields` (including `Link.request_header` / `Link.fail_due_arp`)
and `Link.wrap_resolved` on both IPv4 and IPv6 hops. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_link
open StackDriven.Prepare (linkTakes)
open StackEffect.Tx (linkMem)
open LinkEffect (LinkQuietFields link_sending6_preserves_quiet_fields)

set_option autoImplicit false

namespace StackGlue.Poll

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

local macro "pop2" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _⟩, _, $h⟩ := Library.bind_ok_inv $h; simp only [Std.uncurry_apply_pair] at $h:ident))

private theorem link_request_header_of_quiet_fields {a b : StackDriven.LinkState}
    (hf : LinkQuietFields a b)
    (h : Link.request_header linkMem a = ok (none, a)) :
    Link.request_header linkMem b = ok (none, b) := by
  have hlenEq : ∀ s1 s2 : StackDriven.LinkState, s1.neighbours = s2.neighbours →
      Link.neighbours_len linkMem s1 = Link.neighbours_len linkMem s2 := by
    intro s1 s2 hn; unfold Link.neighbours_len; rw [hn]
  have hupCapEq : ∀ s1 s2 : StackDriven.LinkState, s1.owed_up = s2.owed_up →
      Link.up_capacity linkMem s1 = Link.up_capacity linkMem s2 := by
    intro s1 s2 ho; unfold Link.up_capacity; rw [ho]
  have hfailEq : ∀ (now : U64) (s1 s2 s1' : StackDriven.LinkState) (at_ : Usize),
      LinkQuietFields s1 s2 →
      Link.fail_due_arp_loop linkMem s1 now at_ = ok s1' →
      ∃ s2', Link.fail_due_arp_loop linkMem s2 now at_ = ok s2' ∧
        LinkQuietFields s1' s2' ∧
        (s1'.owed_up_len = s1.owed_up_len → s2' = s2) := by
    intro now
    have hi : ∀ (s1 : StackDriven.LinkState) (at_ : Usize) (s1' : StackDriven.LinkState),
        Link.fail_due_arp_loop linkMem s1 now at_ = ok s1' →
        s1.owed_up_len.val ≤ s1'.owed_up_len.val ∧
        ∀ s2, LinkQuietFields s1 s2 →
        ∃ s2', Link.fail_due_arp_loop linkMem s2 now at_ = ok s2' ∧
          LinkQuietFields s1' s2' ∧
          (s1'.owed_up_len = s1.owed_up_len → s2' = s2) := by
      apply Link.fail_due_arp_loop.fixpoint_induct linkMem now
        (motive := fun loop => ∀ s1 at_ s1', loop s1 at_ = ok s1' →
          s1.owed_up_len.val ≤ s1'.owed_up_len.val ∧
          ∀ s2, LinkQuietFields s1 s2 →
          ∃ s2', Link.fail_due_arp_loop linkMem s2 now at_ = ok s2' ∧
            LinkQuietFields s1' s2' ∧
            (s1'.owed_up_len = s1.owed_up_len → s2' = s2))
      · exact Loop.answers_admissible2 _
      · intro loop ih s1 at_ s1' hrun
        dsimp only at hrun
        obtain ⟨cnt, hcnt, hrun⟩ := Library.bind_ok_inv hrun
        by_cases hlt : at_ < cnt
        · rw [ite_eq_left hlt] at hrun
          obtain ⟨sl, hsl, hrun⟩ := Library.bind_ok_inv hrun
          obtain ⟨n, hn, hrun⟩ := Library.bind_ok_inv hrun
          obtain ⟨b, hb, hrun⟩ := Library.bind_ok_inv hrun
          obtain ⟨t1, ht1, hrun⟩ := Library.bind_ok_inv hrun
          obtain ⟨at1, hat1, hrun⟩ := Library.bind_ok_inv hrun
          obtain ⟨hle2, hih2⟩ := ih t1 at1 s1' hrun
          have hstep : ∀ s2, LinkQuietFields s1 s2 →
              ∃ t2, (if b = true then
                if n.sent = ARP_ATTEMPTS then do
                  let b1 ← spaced n.asked now
                  if b1 = true then do
                    let i1 ← Link.up_capacity linkMem s2
                    let (b2, self2) ← Link.queue_up linkMem s2 (OwedUp.Unreachable4 n.address) i1
                    if b2 = true then do
                      let (s1, as_mut_back) ←
                        linkMem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut self2.neighbours
                      let (n1, index_mut_back) ← Slice.index_mut_usize s1 at_
                      let i2 ← lift (core.num.U64.saturating_add now self2.unreachable_ms)
                      let s2 := index_mut_back { n1 with kept := Kept.Empty, «until» := i2, want := Want.No }
                      ok { self2 with neighbours := as_mut_back s2 }
                    else ok self2
                  else ok s2
                else ok s2
              else ok s2) = ok t2 ∧ LinkQuietFields t1 t2 ∧
              s1.owed_up_len.val ≤ t1.owed_up_len.val ∧
              (t1.owed_up_len = s1.owed_up_len → t1 = s1 ∧ t2 = s2) := by
            intro s2 hq
            by_cases hbT : b = true
            · rw [ite_eq_left hbT] at ht1 ⊢
              by_cases hsA : n.sent = ARP_ATTEMPTS
              · rw [ite_eq_left hsA] at ht1 ⊢
                obtain ⟨b1, hb1, ht1⟩ := Library.bind_ok_inv ht1
                rw [hb1, Std.bind_ok]
                by_cases hb1T : b1 = true
                · rw [ite_eq_left hb1T] at ht1 ⊢
                  obtain ⟨cap, hcap, ht1⟩ := Library.bind_ok_inv ht1
                  rw [← hupCapEq s1 s2 hq.owed_up, hcap, Std.bind_ok]
                  obtain ⟨⟨b2, q1⟩, hqu, ht1⟩ := Library.bind_ok_inv ht1
                  simp only [Std.uncurry_apply_pair] at ht1
                  unfold Link.queue_up at hqu
                  by_cases hroom : s1.owed_up_len < cap
                  · rw [ite_eq_left hroom] at hqu
                    obtain ⟨cap2, hcap2, hqu⟩ := Library.bind_ok_inv hqu
                    obtain ⟨atU, hatU, hqu⟩ := Library.bind_ok_inv hqu
                    obtain ⟨atU1, hatU1, hqu⟩ := Library.bind_ok_inv hqu
                    obtain ⟨⟨slU, backU⟩, hmutU, hqu⟩ := Library.bind_ok_inv hqu
                    simp only [Std.uncurry_apply_pair] at hqu
                    obtain ⟨slU1, hupdU, hqu⟩ := Library.bind_ok_inv hqu
                    obtain ⟨len1, hlen1, hqu⟩ := Library.bind_ok_inv hqu
                    cases Library.ok_inj hqu
                    have hqu2 : Link.queue_up linkMem s2 (OwedUp.Unreachable4 n.address) cap =
                        ok (true, { s2 with owed_up := backU slU1, owed_up_len := len1 }) := by
                      unfold Link.queue_up
                      rw [← hq.owed_up_len, ite_eq_left hroom, ← hupCapEq s1 s2 hq.owed_up, hcap2,
                        Std.bind_ok, ← hq.owed_up_start, hatU, Std.bind_ok, hatU1, Std.bind_ok,
                        ← hq.owed_up, hmutU, Std.bind_ok, Std.uncurry_apply_pair, hupdU, Std.bind_ok,
                        hlen1, Std.bind_ok]
                    rw [hqu2, Std.bind_ok, Std.uncurry_apply_pair, ite_eq_left rfl]
                    rw [ite_eq_left rfl] at ht1
                    obtain ⟨⟨slN, backN⟩, hmutN, ht1⟩ := Library.bind_ok_inv ht1
                    simp only [Std.uncurry_apply_pair] at ht1
                    obtain ⟨⟨n1, backI⟩, hidxN, ht1⟩ := Library.bind_ok_inv ht1
                    simp only [Std.uncurry_apply_pair] at ht1
                    obtain ⟨i2, hi2, ht1⟩ := Library.bind_ok_inv ht1
                    cases Library.ok_inj ht1
                    have hmutN' : linkMem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut s1.neighbours =
                        ok (slN, backN) := hmutN
                    rw [← hq.neighbours, hmutN', Std.bind_ok, Std.uncurry_apply_pair, hidxN,
                      Std.bind_ok, Std.uncurry_apply_pair, ← hq.unreachable_ms, hi2, Std.bind_ok]
                    have hinc : s1.owed_up_len.val + 1 = len1.val := by
                      obtain ⟨z, hz, hzv⟩ := Library.ok_of_spec (UScalar.add_spec (x := s1.owed_up_len)
                        (y := 1#usize) (by
                          have h1 : cap.val ≤ Usize.max := by scalar_tac
                          have h2 : s1.owed_up_len.val < cap.val := hroom
                          scalar_tac))
                      rw [hz] at hlen1; cases Library.ok_inj hlen1; scalar_tac
                    exact ⟨_, rfl, by
                      dsimp only
                      exact ⟨hq.now, hq.arp_due, hq.owed_len, hq.deferred, hq.addresses_len,
                        rfl, hq.neighbours_used, hq.keep_ms, rfl, rfl,
                        hq.owed_up_start, rfl⟩,
                      by dsimp only; omega, fun he => by
                        have hle : len1.val = s1.owed_up_len.val := congrArg UScalar.val he
                        omega⟩
                  · rw [ite_eq_right hroom] at hqu; cases Library.ok_inj hqu
                    have hqu2 : Link.queue_up linkMem s2 (OwedUp.Unreachable4 n.address) cap = ok (false, s2) := by
                      unfold Link.queue_up; rw [← hq.owed_up_len, ite_eq_right hroom]
                    rw [hqu2, Std.bind_ok, Std.uncurry_apply_pair, ite_eq_right Bool.false_ne_true]
                    rw [ite_eq_right Bool.false_ne_true] at ht1; cases Library.ok_inj ht1
                    exact ⟨s2, rfl, hq, le_rfl, fun _ => ⟨rfl, rfl⟩⟩
                · rw [ite_eq_right hb1T] at ht1 ⊢; cases Library.ok_inj ht1
                  exact ⟨s2, rfl, hq, le_rfl, fun _ => ⟨rfl, rfl⟩⟩
              · rw [ite_eq_right hsA] at ht1 ⊢; cases Library.ok_inj ht1
                exact ⟨s2, rfl, hq, le_rfl, fun _ => ⟨rfl, rfl⟩⟩
            · rw [ite_eq_right hbT] at ht1 ⊢; cases Library.ok_inj ht1
              exact ⟨s2, rfl, hq, le_rfl, fun _ => ⟨rfl, rfl⟩⟩
          obtain ⟨_, _, _, hmono1, _⟩ := hstep s1 (LinkQuietFields.refl s1)
          refine ⟨Nat.le_trans hmono1 hle2, fun s2 hq => ?_⟩
          obtain ⟨t2, ht2, hqt, _, hstay⟩ := hstep s2 hq
          obtain ⟨s2', hs2', hq', hstay'⟩ := hih2 t2 hqt
          refine ⟨s2', ?_, hq', fun hol => ?_⟩
          · rw [Link.fail_due_arp_loop, ← hlenEq s1 s2 hq.neighbours, hcnt, Std.bind_ok, ite_eq_left hlt]
            have hsl' : linkMem.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref s1.neighbours = ok sl := hsl
            rw [← hq.neighbours, hsl', Std.bind_ok, hn, Std.bind_ok, hb, Std.bind_ok, ht2,
              Std.bind_ok, hat1, Std.bind_ok]
            exact hs2'
          · have heqLen : t1.owed_up_len = s1.owed_up_len := by
              apply UScalar.eq_of_val_eq
              have h1 : s1'.owed_up_len.val = s1.owed_up_len.val := congrArg UScalar.val hol
              omega
            obtain ⟨ht1Eq, ht2Eq⟩ := hstay heqLen
            subst ht1Eq; subst ht2Eq
            exact hstay' hol
        · rw [ite_eq_right hlt] at hrun
          cases Library.ok_inj hrun
          refine ⟨le_rfl, fun s2 hq => ⟨s2, ?_, hq, fun _ => rfl⟩⟩
          rw [Link.fail_due_arp_loop, ← hlenEq s1 s2 hq.neighbours, hcnt, Std.bind_ok, ite_eq_right hlt]
    intro s1 s2 s1' at_ hq hrun; exact (hi s1 at_ s1' hrun).2 s2 hq
  cases (LinkEffect.request_header_effect linkMem a none a).mp h with
  | early hlt =>
    rw [LinkEffect.request_header_effect]
    exact .early (by rw [← hf.now, ← hf.arp_due]; exact hlt)
  | scanned hdue hfail hscan =>
    have hscan_decomp : ∀ {u out : StackDriven.LinkState} {now : U64},
        LinkEffect.RequestHeaderScan linkMem u now none out →
        ∃ idx cnt nxt pl,
          Link.wanted linkMem u now = ok idx ∧
          Link.neighbours_len linkMem u = ok cnt ∧
          idx = cnt ∧
          Link.next_arp linkMem u = ok nxt ∧
          Link.free_place linkMem u now = ok pl ∧
          out = { u with arp_due := LinkEffect.idleDue nxt now pl cnt } := by
      intro u out now hs
      cases hs with
      | idle hw hl hm hn hf_ => exact ⟨_, _, _, _, hw, hl, hm, hn, hf_, rfl⟩
    obtain ⟨idx, cnt, nxt, pl, hwant, hlen, hmiss, hnext, hfree, haOut⟩ := hscan_decomp hscan
    rename_i s1
    have hol : s1.owed_up_len = a.owed_up_len := (congrArg Link.owed_up_len haOut).symm
    have harpEq : LinkEffect.idleDue nxt a.now pl cnt = a.arp_due :=
      (congrArg Link.arp_due haOut).symm
    obtain ⟨s2, hfail2, hq2, hstay2⟩ := hfailEq a.now a b s1 0#usize hf hfail
    have hs2Eq : s2 = b := hstay2 hol
    subst s2
    have hwant2 : Link.wanted linkMem b b.now = ok idx := by
      unfold Link.wanted at hwant ⊢
      rw [← hlenEq s1 b hq2.neighbours, ← hq2.addresses_len, ← hq2.neighbours, ← hf.now]; exact hwant
    have hlen2 : Link.neighbours_len linkMem b = ok cnt := by
      rw [← hlenEq s1 b hq2.neighbours]; exact hlen
    have hnext2 : Link.next_arp linkMem b = ok nxt := by
      have hLoopEq : ∀ (a1 a2 : StackDriven.LinkState) (c : Usize) (best : U64) (at_ : Usize),
          a1.neighbours = a2.neighbours →
          ∀ r,
            Link.next_arp_loop linkMem a1.medium a1.receive_limit a1.device_mtu a1.address
              a1.addresses a1.addresses_len a1.ipv4_broadcasts a1.broadcasts_capacity
              a1.broadcasts_len a1.neighbours a1.neighbours_used a1.neighbour_hint
              a1.keep_ms a1.unreachable_ms a1.resolution_serial a1.nd a1.owed a1.owed_start
              a1.owed_len a1.owed_up a1.owed_up_start a1.owed_up_len a1.upward_notices
              a1.now a1.due a1.arp_due a1.deferred a1.last_deferral a1.prior_deferral c best at_ = ok r →
            Link.next_arp_loop linkMem a2.medium a2.receive_limit a2.device_mtu a2.address
              a2.addresses a2.addresses_len a2.ipv4_broadcasts a2.broadcasts_capacity
              a2.broadcasts_len a2.neighbours a2.neighbours_used a2.neighbour_hint
              a2.keep_ms a2.unreachable_ms a2.resolution_serial a2.nd a2.owed a2.owed_start
              a2.owed_len a2.owed_up a2.owed_up_start a2.owed_up_len a2.upward_notices
              a2.now a2.due a2.arp_due a2.deferred a2.last_deferral a2.prior_deferral c best at_ = ok r := by
        intro a1 a2 c best at_ hn r hrun
        revert best at_ r
        apply Link.next_arp_loop.fixpoint_induct linkMem a1.medium a1.receive_limit a1.device_mtu
          a1.address a1.addresses a1.addresses_len a1.ipv4_broadcasts a1.broadcasts_capacity
          a1.broadcasts_len a1.neighbours a1.neighbours_used a1.neighbour_hint a1.keep_ms
          a1.unreachable_ms a1.resolution_serial a1.nd a1.owed a1.owed_start a1.owed_len
          a1.owed_up a1.owed_up_start a1.owed_up_len a1.upward_notices a1.now a1.due a1.arp_due
          a1.deferred a1.last_deferral a1.prior_deferral c
          (motive := fun loop => ∀ best at_ r, loop best at_ = ok r →
            Link.next_arp_loop linkMem a2.medium a2.receive_limit a2.device_mtu a2.address
              a2.addresses a2.addresses_len a2.ipv4_broadcasts a2.broadcasts_capacity
              a2.broadcasts_len a2.neighbours a2.neighbours_used a2.neighbour_hint
              a2.keep_ms a2.unreachable_ms a2.resolution_serial a2.nd a2.owed a2.owed_start
              a2.owed_len a2.owed_up a2.owed_up_start a2.owed_up_len a2.upward_notices
              a2.now a2.due a2.arp_due a2.deferred a2.last_deferral a2.prior_deferral c best at_ = ok r)
        · exact Loop.answers_admissible2 _
        · intro loop ih best at_ r hrun
          dsimp only at hrun
          rw [Link.next_arp_loop]
          split at hrun
          · rename_i hlt; rw [ite_eq_left hlt]
            obtain ⟨sl, hsl, hrun⟩ := Library.bind_ok_inv hrun
            have hsl' : linkMem.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref a1.neighbours = ok sl := hsl
            rw [← hn, hsl', Std.bind_ok]
            obtain ⟨n, hni, hrun⟩ := Library.bind_ok_inv hrun; rw [hni, Std.bind_ok]
            obtain ⟨b0, hb0, hrun⟩ := Library.bind_ok_inv hrun; rw [hb0, Std.bind_ok]
            obtain ⟨b1, hb1, hrun⟩ := Library.bind_ok_inv hrun; rw [hb1, Std.bind_ok]
            obtain ⟨due1, hdue1, hrun⟩ := Library.bind_ok_inv hrun
            have hdue1' : (if (b0 && b1) = true then do
                let ready ← if n.sent = ARP_ATTEMPTS then spaced_from n.asked
                  else Link.ready_at linkMem { a2 with neighbours := a1.neighbours } at_
                let ready1 ← if ready = core.num.U64.MAX then core.num.U64.MAX - 1#u64 else ok ready
                if ready1 < best then ok ready1 else ok best
              else ok best) = ok due1 := by
              by_cases hbb : (b0 && b1) = true
              · rw [ite_eq_left hbb] at hdue1 ⊢
                obtain ⟨rdy, hrdy, hdue1⟩ := Library.bind_ok_inv hdue1
                have hrdy' : (if n.sent = ARP_ATTEMPTS then spaced_from n.asked
                    else Link.ready_at linkMem { a2 with neighbours := a1.neighbours } at_) = ok rdy := by
                  by_cases hsA : n.sent = ARP_ATTEMPTS
                  · rw [ite_eq_left hsA] at hrdy ⊢; exact hrdy
                  · rw [ite_eq_right hsA] at hrdy ⊢
                    unfold Link.ready_at at hrdy ⊢; exact hrdy
                rw [hrdy', Std.bind_ok]; exact hdue1
              · rw [ite_eq_right hbb] at hdue1 ⊢; exact hdue1
            rw [hdue1', Std.bind_ok]
            obtain ⟨at1, hat1, hrun⟩ := Library.bind_ok_inv hrun; rw [hat1, Std.bind_ok]
            rw [hn]
            exact ih due1 at1 r hrun
          · rename_i hnlt; rw [ite_eq_right hnlt]; exact hrun
      unfold Link.next_arp at hnext ⊢
      by_cases haddr0 : s1.addresses_len = 0#usize
      · rw [ite_eq_left haddr0] at hnext
        rw [← hq2.addresses_len, ite_eq_left haddr0]; exact hnext
      · rw [ite_eq_right haddr0] at hnext
        rw [← hq2.addresses_len, ite_eq_right haddr0, hq2.addresses_len]
        obtain ⟨c, hc, hnext⟩ := Library.bind_ok_inv hnext
        rw [← hlenEq s1 b hq2.neighbours, hc, Std.bind_ok]
        exact hLoopEq s1 b c core.num.U64.MAX 0#usize hq2.neighbours nxt hnext
    have hfree2 : Link.free_place linkMem b b.now = ok pl := by
      have hfreeLoopEq : ∀ (k r : Usize),
          Link.first_free_loop linkMem s1 a.now cnt k = ok r →
          Link.first_free_loop linkMem b a.now cnt k = ok r := by
        apply Link.first_free_loop.fixpoint_induct linkMem s1 a.now cnt
          (motive := fun loop => ∀ k r, loop k = ok r → Link.first_free_loop linkMem b a.now cnt k = ok r)
        · exact Loop.answers_admissible1 _
        · intro lp ilp k r hr
          dsimp only at hr
          rw [Link.first_free_loop]
          split at hr
          · rename_i hlt; rw [ite_eq_left hlt]
            obtain ⟨bf, hbf, hr⟩ := Library.bind_ok_inv hr
            have hbf' : Link.free linkMem b k a.now = ok bf := by
              unfold Link.free Link.held at hbf ⊢
              rw [← hq2.neighbours]; exact hbf
            rw [hbf', Std.bind_ok]
            split at hr
            · rename_i hbt; rw [ite_eq_left hbt]; exact hr
            · rename_i hbfF; rw [ite_eq_right hbfF]
              obtain ⟨k1, hk1, hr⟩ := Library.bind_ok_inv hr
              rw [hk1, Std.bind_ok]; exact ilp k1 r hr
          · rename_i hnlt; rw [ite_eq_right hnlt]; exact hr
      unfold Link.free_place Link.first_empty Link.first_free at hfree ⊢
      rw [← hq2.neighbours, ← hlenEq s1 b hq2.neighbours, ← hf.now]
      obtain ⟨emp, hemp, hfree⟩ := Library.bind_ok_inv hfree
      rw [hemp, Std.bind_ok]
      obtain ⟨c0, hc0, hfree⟩ := Library.bind_ok_inv hfree
      rw [hc0, Std.bind_ok]
      by_cases hltE : emp < c0
      · rw [ite_eq_left hltE] at hfree ⊢; exact hfree
      · rw [ite_eq_right hltE] at hfree ⊢
        obtain ⟨c1, hc1, hfree⟩ := Library.bind_ok_inv hfree
        rw [Std.bind_ok]
        rw [hlen] at hc0 hc1; cases Library.ok_inj hc0; cases Library.ok_inj hc1
        exact hfreeLoopEq 0#usize pl hfree
    have hdueEq : LinkEffect.idleDue nxt b.now pl cnt = b.arp_due := by
      rw [← hf.now, harpEq, hf.arp_due]
    have hbEq : { b with arp_due := LinkEffect.idleDue nxt b.now pl cnt } = b := by
      cases b; simp [hdueEq]
    rw [LinkEffect.request_header_effect]
    have hrun2 := LinkEffect.RequestHeaderRun.scanned (mem := linkMem) (s := b) (s1 := b)
      (by rw [← hf.now, ← hf.arp_due]; exact hdue)
      (by rw [← hf.now]; exact hfail2)
      (LinkEffect.RequestHeaderScan.idle hwant2 hlen2 hmiss hnext2 hfree2)
    rwa [hbEq] at hrun2

theorem link_prepare_none_of_quiet_fields {a b : StackDriven.LinkState} {tick : U64}
    (hf : LinkQuietFields a b)
    (hndA : a.now < a.due) (hndB : b.now < b.due) (hempty : a.owed_len = 0#usize)
    (hprep : linkTakes.LayerInst.prepare a tick = ok (none, a)) :
    linkTakes.LayerInst.prepare b tick = ok (none, b) := by
  have hge : min tick.val (U64.max - 1) ≤ a.now.val := LinkLayerTop.prepare_now_ge hprep
  have hadvNowA : LinkEffect.advancedNow a.now tick = a.now := by
    apply UScalar.eq_of_val_eq
    rw [LinkEffect.advancedNow_val]; omega
  have hadvA : Link.advance linkMem a tick = ok a := by
    rw [LinkEffect.advance_eq]; congr 1
    cases a; simp [LinkEffect.advancedLink, hadvNowA]
  have hadvB : Link.advance linkMem b tick = ok b := by
    rw [LinkEffect.advance_eq]; congr 1
    have hadvNowB : LinkEffect.advancedNow b.now tick = b.now := by rw [← hf.now]; exact hadvNowA
    cases b; simp [LinkEffect.advancedLink, hadvNowB]
  change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare linkMem a tick = ok (none, a) at hprep
  change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare linkMem b tick = ok (none, b)
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare at hprep ⊢
  rw [hadvA, Std.bind_ok] at hprep
  rw [hadvB, Std.bind_ok]
  have hnoO_a : ¬ (0#usize < a.owed_len) := by rw [hempty]; exact lt_irrefl _
  have hnoO_b : ¬ (0#usize < b.owed_len) := by rw [← hf.owed_len, hempty]; exact lt_irrefl _
  rw [ite_eq_right (not_le_of_gt hndA), Std.bind_ok, ite_eq_right hnoO_a, Std.bind_ok,
    ite_eq_left hempty, ite_eq_right (not_le_of_gt hndA)] at hprep
  rw [ite_eq_right (not_le_of_gt hndB), Std.bind_ok, ite_eq_right hnoO_b, Std.bind_ok,
    ite_eq_left (hf.owed_len.symm.trans hempty), ite_eq_right (not_le_of_gt hndB)]
  by_cases harp : a.now < a.arp_due
  · rw [ite_eq_left harp] at hprep
    rw [ite_eq_left (by rw [← hf.now, ← hf.arp_due]; exact harp)]
  · rw [ite_eq_right harp] at hprep
    rw [ite_eq_right (by rw [← hf.now, ← hf.arp_due]; exact harp)]
    obtain ⟨d, hdefA, hprep⟩ := Library.bind_ok_inv hprep
    have hdefB : Link.deferred_now linkMem b = ok d := by
      unfold Link.deferred_now at hdefA ⊢
      rw [← hf.deferred, ← hf.now]; exact hdefA
    rw [hdefB, Std.bind_ok]
    by_cases hd : d = true
    · rw [ite_eq_left hd]
    · rw [ite_eq_right hd] at hprep ⊢
      exact link_request_header_of_quiet_fields hf hprep

/-- `Link.wrap_resolved` on IPv4 or bare IP preserves raw `Link.prepare = ok (none, ·)`
unconditionally (zero clock bound). -/
theorem link_wrap_resolved_v4_keeps_prepare_none {l l' : StackDriven.LinkState} {tick : U64}
    {req : fictionet_interface_packets.Frame U32} {mac : Std.Array U8 6#usize}
    {out out' : Slice U8} {a : Std.Array U8 4#usize}
    (hhop : req.next_hop = .V4 a)
    (h : Link.wrap_resolved linkMem l tick req mac out = ok (l', out'))
    (hprep : linkTakes.LayerInst.prepare l tick = ok (none, l)) :
    linkTakes.LayerInst.prepare l' tick = ok (none, l') := by
  cases LinkEffect.wrap_resolved_to_run linkMem h with
  | bare _ => exact hprep
  | v4 _ _ _ _ => exact hprep
  | v6 _ h6 _ _ _ => rw [hhop] at h6; cases h6

/-- `Link.wrap_resolved` transfers raw `Link.prepare = ok (none, ·)` whenever
`l.now < l.due`, `l.owed_len = 0`, `l.now ≤ tick`, and `tick < U64.max - 1`
(including `Link.request_header = ok (none, ·)`). -/
theorem link_wrap_resolved_keeps_prepare_none_of_ndFuture_empty {l l' : StackDriven.LinkState}
    {tick : U64} {req : fictionet_interface_packets.Frame U32} {mac : Std.Array U8 6#usize}
    {out out' : Slice U8}
    (h : Link.wrap_resolved linkMem l tick req mac out = ok (l', out'))
    (hnd : l.now < l.due) (hempty : l.owed_len = 0#usize)
    (hclk : l.now.val ≤ tick.val) (hlt : tick.val < U64.max - 1)
    (hprep : linkTakes.LayerInst.prepare l tick = ok (none, l)) :
    linkTakes.LayerInst.prepare l' tick = ok (none, l') := by
  cases LinkEffect.wrap_resolved_to_run linkMem h with
  | bare _ => exact hprep
  | v4 _ _ _ _ => exact hprep
  | v6 _ _ hwrap _ _ =>
    unfold Link.wrapping6 at hwrap
    obtain ⟨s1, hadv, hwrap1⟩ := Library.bind_ok_inv hwrap
    have hge : min tick.val (U64.max - 1) ≤ l.now.val := LinkLayerTop.prepare_now_ge hprep
    have hs1Eq : s1 = l := by
      rw [LinkEffect.advance_eq] at hadv; cases Library.ok_inj hadv
      have hadvNow : LinkEffect.advancedNow l.now (Machines.callNow tick) = l.now := by
        apply UScalar.eq_of_val_eq
        rw [LinkEffect.advancedNow_val, Machines.callNow_val]; omega
      cases l; simp [LinkEffect.advancedLink, hadvNow]
    subst hs1Eq
    obtain ⟨_, _, hsend⟩ := Library.bind_ok_inv hwrap1
    obtain ⟨hf, hnd'⟩ := link_sending6_preserves_quiet_fields hempty hsend
    exact link_prepare_none_of_quiet_fields hf hnd
      (hnd' hnd (Nat.lt_of_le_of_lt hclk hlt)) hempty hprep


#print axioms link_wrap_resolved_v4_keeps_prepare_none
#print axioms link_wrap_resolved_keeps_prepare_none_of_ndFuture_empty

end StackGlue.Poll
