import NetProofs.Lemmas.Configured.Add6
import StackProofs.Effect.Stack.Configure6
import StackProofs.Effect.Stack.Configure6Loop

/-! # `Stack::configure6`, on the IP side

`configure6` empties IP's IPv6 table and hands it, through `Host::add6`,
each of the stack's IPv6 addresses the link reports assigned; it then sets
the IPv6 default gateway (the configured one, or the link's default router)
and forgets the IPv6 next hop looked up. With no ICMP message owed nothing
else in IP changes. -/

open Aeneas Aeneas.Std Result
open fictionet_stack fictionet_layer_ip

set_option autoImplicit false

namespace NetConfigured

private theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

/-- `configure6`'s loop takes, through `Host::add6`, addresses the link
reports assigned. -/
theorem configure6_loop_took {R MB : Usize} (a : Std.Array Cidr6 8#usize) (limit : Usize) (link : LinkLayerState.ArrayLink) :
    ∀ (n : Nat) (j : Usize) (host host' : StackHost R MB), limit.val - j.val = n →
      Stack.configure6_loop a limit link host j = ok host' →
      ∃ l, TookAll6 host l host' ∧ ∀ e ∈ l, ∃ r,
        fictionet_layer_link.discovery.Link.report LinkLayerState.Mem link e.address =
          ok (some (.Assigned r)) := by
  intro n
  induction n with
  | zero =>
    intro j host host' hn run
    rw [StackEffect.configure6_loop_eq] at run
    have hge : ¬ (j < limit) := by scalar_tac
    simp only [hge, ↓reduceIte, ok.injEq] at run
    subst run
    exact ⟨[], .nil, fun e he => by simp at he⟩
  | succ n ih =>
    intro j host host' hn run
    rw [StackEffect.configure6_loop_eq] at run
    have hlt : j < limit := by scalar_tac
    simp only [hlt, ↓reduceIte] at run
    obtain ⟨cidr, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨report, hreport, run⟩ := Library.bind_ok_inv run
    obtain ⟨assigned, hassigned, run⟩ := Library.bind_ok_inv run
    obtain ⟨host1, hhost1, run⟩ := Library.bind_ok_inv run
    obtain ⟨j1, hj1, run⟩ := Library.bind_ok_inv run
    obtain ⟨j1', hj1', hj1v⟩ := ok_of_spec (Usize.add_spec (x := j) (y := 1#usize) (by scalar_tac))
    rw [hj1', ok.injEq] at hj1
    subst hj1
    have one : (1#usize : Usize).val = 1 := rfl
    obtain ⟨l, all, reported⟩ := ih j1' host1 host' (by omega) run
    cases assigned with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hhost1
      subst hhost1
      exact ⟨l, all, reported⟩
    | true =>
      simp only [↓reduceIte] at hhost1
      obtain ⟨⟨b, host2⟩, hadd, hret⟩ := Library.bind_ok_inv hhost1
      have same : host2 = host1 := Result.ok_injective hret
      subst same
      have receipt : ∃ r, fictionet_layer_link.discovery.Link.report LinkLayerState.Mem link
          cidr.address = ok (some (.Assigned r)) := by
        cases report with
        | none => simp at hassigned
        | some result =>
          cases result <;> simp at hassigned
          exact ⟨_, hreport⟩
      cases b with
      | true =>
        refine ⟨cidr :: l, .cons hadd all, fun e he => ?_⟩
        rcases List.mem_cons.mp he with rfl | later
        · exact receipt
        · exact reported e later
      | false =>
        have back := (stack_add6 hadd).2.2.1 rfl
        rw [back] at all
        exact ⟨l, all, reported⟩

/-- What `configure6` does to IP when no ICMP message is owed. -/
theorem configure6_took {R MB : Usize} {s s' : Stack R MB} (run : Stack.configure6 s = ok s')
    (empty : s.ip.host.icmp.len = 0#usize) :
    ∃ (l6 : List Cidr6) (h6 : StackHost R MB) (gw : U128),
      TookAll6 { s.ip.host with v6_len := 0#usize } l6 h6 ∧
      (∀ e ∈ l6, ∃ r, fictionet_layer_link.discovery.Link.report LinkLayerState.Mem s.link e.address =
        ok (some (.Assigned r))) ∧
      (s.gateway6 ≠ 0#u128 → gw = s.gateway6) ∧
      (s.gateway6 = 0#u128 →
        fictionet_layer_link.nd.Nd.default_router LinkLayerState.Mem s.link.nd = ok gw) ∧
      s'.ip = { s.ip with host := { h6 with config := { h6.config with gateway6 := gw }, last6 := (0#u128, 0#u128, none), last6_until := core.num.U64.MAX } } ∧
      s'.link = s.link ∧ s'.last_now = s.last_now := by
  rw [StackEffect.configure6_eq] at run
  obtain ⟨host, hloop, run⟩ := TcpLayerArrive.bind_ok_inv run
  obtain ⟨⟨link, gateway⟩, hgateway, run⟩ := TcpLayerArrive.bind_ok_inv run
  obtain ⟨l6, all, reported⟩ := configure6_loop_took s.addrs6 s.addrs6_len s.link _ 0#usize _ host rfl hloop
  have shape := all.frame
  have hicmp : host.icmp.len = 0#usize := by rw [shape]; exact empty
  have hgw : link = s.link ∧ (s.gateway6 ≠ 0#u128 → gateway = s.gateway6) ∧
      (s.gateway6 = 0#u128 →
        fictionet_layer_link.nd.Nd.default_router LinkLayerState.Mem s.link.nd = ok gateway) := by
    by_cases hg : s.gateway6 = 0#u128
    · simp only [hg, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hgateway
      obtain ⟨d, hd, hret⟩ := TcpLayerArrive.bind_ok_inv hgateway
      obtain ⟨hl, he⟩ := Prod.mk.inj (Result.ok_injective hret)
      exact ⟨hl.symm, fun hne => absurd hg hne, fun _ => he ▸ hd⟩
    · have hne : (s.gateway6 != 0#u128) = true := by simpa using hg
      simp only [hne, ↓reduceIte] at hgateway
      obtain ⟨hl, he⟩ := Prod.mk.inj (Result.ok_injective hgateway)
      exact ⟨hl.symm, fun _ => he.symm, fun h0 => absurd h0 hg⟩
  obtain ⟨host1, hhost1, run⟩ := TcpLayerArrive.bind_ok_inv run
  simp only [hicmp, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hhost1
  subst hhost1
  obtain ⟨⟨v4s, v6s⟩, _, run⟩ := TcpLayerArrive.bind_ok_inv run
  iterate 23 obtain ⟨_, _, run⟩ := TcpLayerArrive.bind_ok_inv run
  have out := TcpLayerArrive.ok_inj run
  rw [← out]
  obtain ⟨rfl, gwne, gw0⟩ := hgw
  exact ⟨l6, host, gateway, all, reported, gwne, gw0, rfl, rfl, rfl⟩

end NetConfigured
