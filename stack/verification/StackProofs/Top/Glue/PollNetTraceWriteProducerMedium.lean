import StackProofs.Top.Glue.PollNetTraceWriteProducerMediumLink
import StackProofs.Top.Glue.LowerDrain
import StackProofs.Effect.Stack.SyncLinkDue
import StackProofs.Effect.Stack.DrainNotice

/-! # Each step of the egress loop keeps Link's medium -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open LinkLayerState

set_option autoImplicit false

namespace StackGlue.Poll

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

local macro "pop2" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _⟩, _, $h⟩ := Library.bind_ok_inv $h; simp only [Std.uncurry_apply_pair] at $h:ident))

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

private theorem sync_keeps_medium {s s' : Stack R MB} (h : Stack.sync_link_due s = ok s') :
    s'.link.medium = s.link.medium := by
  rw [StackEffect.sync_link_due_eq] at h
  split at h <;> (cases Library.ok_inj h; rfl)

private theorem prepare_link_keeps_medium {s mid : Stack R MB} {o : Option tx.LinkPlan}
    (h : tx.Stack.prepare_link s = ok (o, mid)) : mid.link.medium = s.link.medium := by
  unfold tx.Stack.prepare_link at h
  obtain ⟨⟨next, _⟩, prepared, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  obtain ⟨_, hsync, h⟩ := Library.bind_ok_inv h
  have kept := (sync_keeps_medium hsync).trans (link_prepare_keeps_medium prepared)
  cases next with
  | none => cases (Library.ok_pair_inj h).2; exact kept
  | some _ =>
    dsimp only at h
    split at h <;> (cases (Library.ok_pair_inj h).2; exact kept)

private theorem prepare_ip_keeps_medium {s mid : Stack R MB} {o : Option tx.IpStep}
    (h : tx.Stack.prepare_ip s = ok (o, mid)) : mid.link.medium = s.link.medium := by
  unfold tx.Stack.prepare_ip at h
  obtain ⟨⟨found, _⟩, -, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  cases found with
  | none => cases (Library.ok_pair_inj h).2; rfl
  | some _ =>
    obtain ⟨⟨sending, l⟩, header, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h
    obtain ⟨⟨l1, _, _⟩, hbranch, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h
    have first := link_header_keeps_medium header
    have second : l1.medium = s.link.medium := by
      cases sending with
      | Now _ =>
        dsimp only at hbranch; pop hbranch; pop hbranch
        simp only [ok.injEq, Prod.mk.injEq] at hbranch
        obtain ⟨rfl, -⟩ := hbranch; exact first
      | Later =>
        dsimp only at hbranch
        obtain ⟨⟨_, _⟩, want, hbranch⟩ := Library.bind_ok_inv hbranch
        simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hbranch
        obtain ⟨rfl, -⟩ := hbranch; exact (link_want_retry_keeps_medium want).trans first
      | Never why =>
        dsimp only at hbranch; pop hbranch
        simp only [ok.injEq, Prod.mk.injEq] at hbranch
        obtain ⟨rfl, -⟩ := hbranch; exact first
    obtain ⟨_, hsync, h⟩ := Library.bind_ok_inv h
    cases (Library.ok_pair_inj h).2
    exact (sync_keeps_medium hsync).trans second

private theorem prepare_lower_ip_keeps_medium {s mid : Stack R MB} {o : Option tx.LowerStep}
    (h : tx.Stack.prepare_lower_ip s = ok (o, mid)) : mid.link.medium = s.link.medium := by
  unfold tx.Stack.prepare_lower_ip at h
  obtain ⟨⟨o1, s1⟩, h1, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  have first := prepare_ip_keeps_medium h1
  cases o1 with
  | none => cases (Library.ok_pair_inj h).2; exact first
  | some step =>
    cases step with
    | Emit _ => cases (Library.ok_pair_inj h).2; exact first
    | DrainLink retry =>
      obtain ⟨⟨next, s2⟩, hpl, h⟩ := Library.bind_ok_inv h
      simp only [Std.uncurry_apply_pair] at h
      have second := (prepare_link_keeps_medium hpl).trans first
      obtain ⟨s3, hs3, h⟩ := Library.bind_ok_inv h
      have third : s3.link.medium = s2.link.medium := by
        cases retry with
        | none => cases Library.ok_inj hs3; rfl
        | some _ =>
          obtain ⟨⟨s4, _⟩, hs4, told⟩ := Library.bind_ok_inv hs3
          have same : s4 = s2 := by
            split_ifs at hs4
            · pop hs4; split_ifs at hs4
              · pop hs4; pop hs4; exact (Library.ok_pair_inj hs4).1.symm
              · exact (Library.ok_pair_inj hs4).1.symm
            · exact (Library.ok_pair_inj hs4).1.symm
          subst same
          pop told
          cases Library.ok_inj told; rfl
      cases next <;> (cases (Library.ok_pair_inj h).2; exact third.trans second)

private theorem prepare_lower_keeps_medium {a b : Stack R MB} {o : Option tx.LowerStep}
    (h : tx.Stack.prepare_lower a = ok (o, b)) : b.link.medium = a.link.medium := by
  have rest : ∀ {c : Stack R MB} {o : Option tx.LowerStep} {due : Bool} {host : Result (StackDifftest.StackHost R MB)},
      c.link.medium = a.link.medium → (if due then tx.Stack.prepare_lower_ip c else do
        let h ← host
        ok (none, { c with ip := { c.ip with host := h } })) = ok (o, b) → b.link.medium = a.link.medium := by
    intro c o due host kept run
    cases due with
    | true => exact (prepare_lower_ip_keeps_medium (by simpa using run)).trans kept
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at run
      pop run
      cases (Library.ok_pair_inj run).2; exact kept
  unfold tx.Stack.prepare_lower at h
  obtain ⟨due, -, h⟩ := Library.bind_ok_inv h
  cases due with
  | true =>
    simp only [↓reduceIte] at h
    unfold tx.Stack.prepare_lower_link at h
    obtain ⟨⟨found, _⟩, prepared, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h
    have kept := prepare_link_keeps_medium prepared
    cases found with
    | some _ => cases (Library.ok_pair_inj h).2; exact kept
    | none => pop h; exact rest kept h
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_, moved, h⟩ := Library.bind_ok_inv h
    pop h
    exact rest (link_advance_keeps_medium moved) h

private theorem emit_lower_keeps_medium {a b : Stack R MB} {step : tx.LowerStep} {buf out : Slice U8}
    (h : tx.Stack.emit_lower a step buf = ok (b, out)) : b.link.medium = a.link.medium := by
  unfold tx.Stack.emit_lower at h
  cases step with
  | Link _ =>
    unfold tx.Stack.emit_link at h; dsimp only at h
    split at h
    · pop2 h
      obtain ⟨⟨_, _⟩, emitted, h⟩ := Library.bind_ok_inv h
      simp only [Std.uncurry_apply_pair] at h
      pop h; pop h
      obtain ⟨_, hsync, h⟩ := Library.bind_ok_inv h
      cases (Library.ok_pair_inj h).1
      exact (sync_keeps_medium hsync).trans (link_emit_keeps_medium emitted)
    · cases (Library.ok_pair_inj h).1; rfl
  | Ip _ =>
    unfold tx.Stack.emit_ip at h; dsimp only at h
    split at h
    · pop2 h; pop2 h; pop2 h
      obtain ⟨⟨_, _⟩, wrapped, h⟩ := Library.bind_ok_inv h
      simp only [Std.uncurry_apply_pair] at h
      pop h
      obtain ⟨_, hsync, h⟩ := Library.bind_ok_inv h
      cases (Library.ok_pair_inj h).1
      exact (sync_keeps_medium hsync).trans (link_wrap_keeps_medium wrapped)
    · cases (Library.ok_pair_inj h).1; rfl

theorem lower_step_keeps_medium {driver : device.Device D} {now : time.Instant} {s next : Stack R MB}
    {dev nextDev : D} {went : iface.Went}
    (step : iface.egress.InterfaceOf.lower_step driver s now dev = ok (went, next, nextDev)) :
    next.link.medium = s.link.medium := by
  unfold iface.egress.InterfaceOf.lower_step at step
  obtain ⟨⟨plan, mid⟩, prepared, step⟩ := Library.bind_ok_inv step
  simp only [Std.uncurry_apply_pair] at step
  have first := prepare_lower_keeps_medium prepared
  cases plan with
  | none => cases Library.ok_inj step; exact first
  | some lowerStep =>
    change iface.egress.InterfaceOf.lower_send driver mid now dev lowerStep = _ at step
    unfold iface.egress.InterfaceOf.lower_send at step
    pop step
    obtain ⟨⟨lent, _⟩, _, step⟩ := Library.bind_ok_inv step
    simp only [Std.uncurry_apply_pair] at step
    cases lent with
    | none => cases Library.ok_inj step; exact first
    | some _ =>
      obtain ⟨⟨_, _⟩, emitted, step⟩ := Library.bind_ok_inv step
      simp only [Std.uncurry_apply_pair] at step
      pop step; cases Library.ok_inj step
      exact (emit_lower_keeps_medium emitted).trans first

theorem lower_drain_keeps_medium {driver : device.Device D} {now : time.Instant} {s out : Stack R MB}
    {dev outDev : D} {before continues marked : Bool}
    (run : LowerDrain driver now s dev before out outDev continues marked) : out.link.medium = s.link.medium := by
  induction run with
  | idle step | blocked step | retry step => exact lower_step_keeps_medium step
  | sent step _ ih => exact ih.trans (lower_step_keeps_medium step)

theorem tcp_step_keeps_medium (isIp : Bool) (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : Socks} {went : iface.Went}
    (step : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s ts dev set =
      ok (went, s', dev', set')) :
    s'.stack.link.medium = s.stack.link.medium := by
  have hDefer : ∀ {a b : Stack R MB} {t t' : fictionet_layer_tcp.Tcp TM B G C O} {n req},
      tx.Stack.defer_tcp_eth tcp.fictionet_layer_tcpmemoryMemoryInst a t n req = ok (b, t') →
      b.link.medium = a.link.medium := by
    intro a b t t' n req hd
    unfold tx.Stack.defer_tcp_eth at hd
    obtain ⟨_, want, hd⟩ := Library.bind_ok_inv hd
    obtain ⟨⟨_, _⟩, asked, hd⟩ := Library.bind_ok_inv hd; simp only [Std.uncurry_apply_pair] at hd
    pop hd
    obtain ⟨_, hsync, hd⟩ := Library.bind_ok_inv hd
    pop hd; cases (Library.ok_pair_inj hd).1
    exact (sync_keeps_medium hsync).trans ((link_resolving_keeps_medium asked).trans (link_want_keeps_medium want))
  have hPrepIp : ∀ {a b : Stack R MB} {t t' : fictionet_layer_tcp.Tcp TM B G C O} {st},
      tx.Stack.prepare_tcp_ip tcp.fictionet_layer_tcpmemoryMemoryInst a t = ok (st, b, t') →
      b.link.medium = a.link.medium := by
    intro a b t t' st hp
    unfold tx.Stack.prepare_tcp_ip at hp
    obtain ⟨⟨o, _⟩, -, hp⟩ := Library.bind_ok_inv hp; simp only [Std.uncurry_apply_pair] at hp
    cases o with
    | none => obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hp); rfl
    | some _ =>
      obtain ⟨sending, -, hp⟩ := Library.bind_ok_inv hp
      cases sending with
      | Now _ | Never _ =>
        pop hp; obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hp); rfl
      | Later =>
        pop hp; pop hp; obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hp); rfl
  have hPrepEth : ∀ {a b : Stack R MB} {t t' : fictionet_layer_tcp.Tcp TM B G C O} {st},
      tx.Stack.prepare_tcp_eth tcp.fictionet_layer_tcpmemoryMemoryInst a t = ok (st, b, t') →
      b.link.medium = a.link.medium := by
    intro a b t t' st hp
    unfold tx.Stack.prepare_tcp_eth at hp
    obtain ⟨⟨o, _⟩, -, hp⟩ := Library.bind_ok_inv hp; simp only [Std.uncurry_apply_pair] at hp
    cases o with
    | none => obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hp); rfl
    | some _ =>
      obtain ⟨sending, -, hp⟩ := Library.bind_ok_inv hp
      cases sending with
      | Now _ =>
        obtain ⟨⟨st_to, _⟩, asked, hp⟩ := Library.bind_ok_inv hp; simp only [Std.uncurry_apply_pair] at hp
        cases st_to with
        | Now _ =>
          pop hp; pop hp
          split at hp <;> (obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hp); exact link_send_to_keeps_medium asked)
        | Later =>
          obtain ⟨⟨_, _⟩, hdef, hp⟩ := Library.bind_ok_inv hp
          simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hp
          obtain ⟨-, rfl, -⟩ := hp
          exact (hDefer hdef).trans (link_send_to_keeps_medium asked)
        | Never _ =>
          pop hp; pop hp; obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hp); exact link_send_to_keeps_medium asked
      | Later =>
        pop hp; pop hp; obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hp); rfl
      | Never _ =>
        pop hp; obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hp); rfl
  have hEmitIp : ∀ {a b : Stack R MB} {t t' : fictionet_layer_tcp.Tcp TM B G C O} {plan buf out'},
      tx.Stack.emit_tcp_ip tcp.fictionet_layer_tcpmemoryMemoryInst a t plan buf = ok (b, t', out') →
      b.link.medium = a.link.medium := by
    intro a b t t' plan buf out' he
    unfold tx.Stack.emit_tcp_ip at he; dsimp only at he
    split at he
    · pop2 he; split at he
      · pop2 he; pop2 he; pop2 he
        obtain ⟨⟨_, _⟩, -, he⟩ := Library.bind_ok_inv he
        simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, -⟩ := he; rfl
      · obtain ⟨rfl, -⟩ := Prod.mk.inj (Library.ok_inj he); rfl
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (Library.ok_inj he); rfl
  have hEmitEth : ∀ {a b : Stack R MB} {t t' : fictionet_layer_tcp.Tcp TM B G C O} {plan buf out'},
      tx.Stack.emit_tcp_eth tcp.fictionet_layer_tcpmemoryMemoryInst a t plan buf = ok (b, t', out') →
      b.link.medium = a.link.medium := by
    intro a b t t' plan buf out' he
    unfold tx.Stack.emit_tcp_eth at he; dsimp only at he
    split at he
    · pop2 he; pop2 he; pop2 he; pop2 he
      obtain ⟨⟨_, _⟩, -, he⟩ := Library.bind_ok_inv he
      simp only [Std.uncurry_apply_pair] at he
      obtain ⟨⟨st1, _⟩, haddr, he⟩ := Library.bind_ok_inv he
      simp only [Std.uncurry_apply_pair] at he
      have kept : st1.link.medium = a.link.medium := by
        cases hnh : plan.link_request.next_hop with
        | V4 _ =>
          rw [hnh] at haddr; pop2 haddr; pop haddr; pop haddr; pop2 haddr; pop haddr; pop haddr
          pop2 haddr; pop haddr; pop haddr; cases (Library.ok_pair_inj haddr).1; rfl
        | V6 _ =>
          rw [hnh] at haddr; pop2 haddr
          obtain ⟨⟨_, _⟩, wrapped, haddr⟩ := Library.bind_ok_inv haddr; simp only [Std.uncurry_apply_pair] at haddr
          obtain ⟨_, hsync, haddr⟩ := Library.bind_ok_inv haddr
          cases (Library.ok_pair_inj haddr).1
          exact (sync_keeps_medium hsync).trans (link_wrap_resolved_keeps_medium wrapped)
      split at he
      · pop2 he; pop he; cases (Library.ok_pair_inj he).1; exact kept
      · cases (Library.ok_pair_inj he).1; exact kept
    · cases (Library.ok_pair_inj he).1; rfl
  unfold iface.egress.InterfaceOf.tcp_step at step
  cases isIp with
  | true =>
    simp only [↓reduceIte] at step
    obtain ⟨⟨tis, _, _⟩, hprep, step⟩ := Library.bind_ok_inv step; simp only [Std.uncurry_apply_pair] at step
    have hr1 := hPrepIp hprep
    cases tis with
    | None | Retry => obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj step); exact hr1
    | Emit _ =>
      obtain ⟨⟨_, _, _, _⟩, hsend, step⟩ := Library.bind_ok_inv step; simp only [Std.uncurry_apply_pair] at step
      unfold iface.egress.InterfaceOf.send_tcp_ip at hsend
      obtain ⟨⟨obuf, _⟩, -, hsend⟩ := Library.bind_ok_inv hsend; simp only [Std.uncurry_apply_pair] at hsend
      cases obuf with
      | none =>
        obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hsend)
        split at step <;> (obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj step); exact hr1)
      | some _ =>
        obtain ⟨⟨_, _, _⟩, hemit, hsend⟩ := Library.bind_ok_inv hsend
        simp only [Std.uncurry_apply_pair] at hsend; pop hsend
        obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hsend)
        have hr2 := (hEmitIp hemit).trans hr1
        split at step <;> (obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj step); exact hr2)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at step
    obtain ⟨⟨tes, _, _⟩, hprep, step⟩ := Library.bind_ok_inv step; simp only [Std.uncurry_apply_pair] at step
    have hr1 := hPrepEth hprep
    cases tes with
    | None | Retry => obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj step); exact hr1
    | Emit _ =>
      obtain ⟨⟨_, _, _, _⟩, hsend, step⟩ := Library.bind_ok_inv step; simp only [Std.uncurry_apply_pair] at step
      unfold iface.egress.InterfaceOf.send_tcp_eth at hsend
      obtain ⟨⟨obuf, _⟩, -, hsend⟩ := Library.bind_ok_inv hsend; simp only [Std.uncurry_apply_pair] at hsend
      cases obuf with
      | none =>
        obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hsend)
        split at step <;> (obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj step); exact hr1)
      | some _ =>
        obtain ⟨⟨_, _, _⟩, hemit, hsend⟩ := Library.bind_ok_inv hsend
        simp only [Std.uncurry_apply_pair] at hsend; pop hsend
        obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hsend)
        have hr2 := (hEmitEth hemit).trans hr1
        split at step <;> (obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj step); exact hr2)

theorem udp_step_keeps_medium (isIp : Bool) (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : Socks} {went : iface.Went}
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s ts dev set =
      ok (went, s', dev', set')) :
    s'.stack.link.medium = s.stack.link.medium := by
  have hUnres : ∀ {a b : Stack R MB} {u u' : fictionet_layer_udp.Udp UM U P Rows Addr} {n req},
      tx.Stack.prepare_udp_unresolved_eth udp.fictionet_layer_udpmemoryMemoryInst a u n req = ok (b, u') →
      b.link.medium = a.link.medium := by
    intro a b u u' n req hd
    unfold tx.Stack.prepare_udp_unresolved_eth at hd
    obtain ⟨_, want, hd⟩ := Library.bind_ok_inv hd
    obtain ⟨⟨_, _⟩, asked, hd⟩ := Library.bind_ok_inv hd; simp only [Std.uncurry_apply_pair] at hd
    pop hd
    obtain ⟨_, hsync, hd⟩ := Library.bind_ok_inv hd
    pop hd; cases (Library.ok_pair_inj hd).1
    exact (sync_keeps_medium hsync).trans ((link_resolving_keeps_medium asked).trans (link_want_keeps_medium want))
  have hPrepIp : ∀ {a b : Stack R MB} {u u' : fictionet_layer_udp.Udp UM U P Rows Addr} {st},
      tx.Stack.prepare_udp_ip udp.fictionet_layer_udpmemoryMemoryInst a u = ok (st, b, u') →
      b.link.medium = a.link.medium := by
    intro a b u u' st hp
    unfold tx.Stack.prepare_udp_ip at hp
    obtain ⟨⟨o, _⟩, -, hp⟩ := Library.bind_ok_inv hp; simp only [Std.uncurry_apply_pair] at hp
    cases o with
    | none => obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hp); rfl
    | some _ =>
      obtain ⟨sending, -, hp⟩ := Library.bind_ok_inv hp
      cases sending with
      | Now _ | Never _ =>
        pop hp; obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hp); rfl
      | Later =>
        pop hp; pop hp; obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hp); rfl
  have hPrepEth : ∀ {a b : Stack R MB} {u u' : fictionet_layer_udp.Udp UM U P Rows Addr} {st},
      tx.Stack.prepare_udp_eth udp.fictionet_layer_udpmemoryMemoryInst a u = ok (st, b, u') →
      b.link.medium = a.link.medium := by
    intro a b u u' st hp
    unfold tx.Stack.prepare_udp_eth at hp
    obtain ⟨⟨o, _⟩, -, hp⟩ := Library.bind_ok_inv hp; simp only [Std.uncurry_apply_pair] at hp
    cases o with
    | none => obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hp); rfl
    | some _ =>
      unfold tx.Stack.prepare_udp_eth_unit at hp
      obtain ⟨⟨sending, _⟩, -, hp⟩ := Library.bind_ok_inv hp; simp only [Std.uncurry_apply_pair] at hp
      cases sending with
      | Now _ =>
        obtain ⟨⟨st_to, _⟩, asked, hp⟩ := Library.bind_ok_inv hp; simp only [Std.uncurry_apply_pair] at hp
        cases st_to with
        | Now _ =>
          pop hp; pop hp
          split at hp <;> (obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hp); exact link_send_to_keeps_medium asked)
        | Later =>
          obtain ⟨⟨_, _⟩, hdef, hp⟩ := Library.bind_ok_inv hp
          simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hp
          obtain ⟨-, rfl, -⟩ := hp
          exact (hUnres hdef).trans (link_send_to_keeps_medium asked)
        | Never _ =>
          pop hp; pop hp; obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hp); exact link_send_to_keeps_medium asked
      | Later =>
        pop hp; pop hp; obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hp); rfl
      | Never _ =>
        pop hp; obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hp); rfl
  have hEmitIp : ∀ {a b : Stack R MB} {u u' : fictionet_layer_udp.Udp UM U P Rows Addr} {plan buf out'},
      tx.Stack.emit_udp_ip udp.fictionet_layer_udpmemoryMemoryInst a u plan buf = ok (b, u', out') →
      b.link.medium = a.link.medium := by
    intro a b u u' plan buf out' he
    unfold tx.Stack.emit_udp_ip at he; dsimp only at he
    split at he
    · pop2 he; pop2 he; pop2 he
      obtain ⟨⟨_, _⟩, -, he⟩ := Library.bind_ok_inv he
      simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, -⟩ := he; rfl
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (Library.ok_inj he); rfl
  have hEmitEth : ∀ {a b : Stack R MB} {u u' : fictionet_layer_udp.Udp UM U P Rows Addr} {plan buf out'},
      tx.Stack.emit_udp_eth udp.fictionet_layer_udpmemoryMemoryInst a u plan buf = ok (b, u', out') →
      b.link.medium = a.link.medium := by
    intro a b u u' plan buf out' he
    unfold tx.Stack.emit_udp_eth at he; dsimp only at he
    split at he
    · pop2 he; pop2 he; pop2 he
      obtain ⟨⟨_, _⟩, -, he⟩ := Library.bind_ok_inv he; simp only [Std.uncurry_apply_pair] at he
      pop2 he
      obtain ⟨⟨_, _⟩, wrapped, he⟩ := Library.bind_ok_inv he; simp only [Std.uncurry_apply_pair] at he
      obtain ⟨⟨_, _⟩, hb, he⟩ := Library.bind_ok_inv he; simp only [Std.uncurry_apply_pair] at he
      obtain ⟨st1, hst1, he⟩ := Library.bind_ok_inv he
      have kept : st1.link.medium = a.link.medium := by
        cases hnh : plan.link_request.next_hop with
        | V4 _ =>
          rw [hnh] at hb; cases (Library.ok_pair_inj hb).2
          simp only [Bool.false_eq_true, ↓reduceIte] at hst1; cases Library.ok_inj hst1
          exact link_wrap_resolved_keeps_medium wrapped
        | V6 _ =>
          rw [hnh] at hb; cases (Library.ok_pair_inj hb).2
          simp only [↓reduceIte] at hst1
          exact (sync_keeps_medium hst1).trans (link_wrap_resolved_keeps_medium wrapped)
      split at he
      · pop2 he; pop he; cases (Library.ok_pair_inj he).1; exact kept
      · cases (Library.ok_pair_inj he).1; exact kept
    · cases (Library.ok_pair_inj he).1; rfl
  unfold iface.egress.InterfaceOf.udp_step at step
  cases isIp with
  | true =>
    simp only [↓reduceIte] at step
    obtain ⟨⟨uis, _, _⟩, hprep, step⟩ := Library.bind_ok_inv step; simp only [Std.uncurry_apply_pair] at step
    have hr1 := hPrepIp hprep
    cases uis with
    | None | Retry => obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj step); exact hr1
    | Emit _ =>
      obtain ⟨⟨_, _, _, _⟩, hsend, step⟩ := Library.bind_ok_inv step; simp only [Std.uncurry_apply_pair] at step
      unfold iface.egress.InterfaceOf.send_udp_ip at hsend
      obtain ⟨⟨obuf, _⟩, -, hsend⟩ := Library.bind_ok_inv hsend; simp only [Std.uncurry_apply_pair] at hsend
      cases obuf with
      | none =>
        obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hsend)
        split at step <;> (obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj step); exact hr1)
      | some _ =>
        obtain ⟨⟨_, _, _⟩, hemit, hsend⟩ := Library.bind_ok_inv hsend
        simp only [Std.uncurry_apply_pair] at hsend; pop hsend
        obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hsend)
        have hr2 := (hEmitIp hemit).trans hr1
        split at step <;> (obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj step); exact hr2)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at step
    obtain ⟨⟨ues, _, _⟩, hprep, step⟩ := Library.bind_ok_inv step; simp only [Std.uncurry_apply_pair] at step
    have hr1 := hPrepEth hprep
    cases ues with
    | None | Retry => obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj step); exact hr1
    | Emit _ =>
      obtain ⟨⟨_, _, _, _⟩, hsend, step⟩ := Library.bind_ok_inv step; simp only [Std.uncurry_apply_pair] at step
      unfold iface.egress.InterfaceOf.send_udp_eth at hsend
      obtain ⟨⟨obuf, _⟩, -, hsend⟩ := Library.bind_ok_inv hsend; simp only [Std.uncurry_apply_pair] at hsend
      cases obuf with
      | none =>
        obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hsend)
        split at step <;> (obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj step); exact hr1)
      | some _ =>
        obtain ⟨⟨_, _, _⟩, hemit, hsend⟩ := Library.bind_ok_inv hsend
        simp only [Std.uncurry_apply_pair] at hsend; pop hsend
        obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hsend)
        have hr2 := (hEmitEth hemit).trans hr1
        split at step <;> (obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj step); exact hr2)


end StackGlue.Poll
