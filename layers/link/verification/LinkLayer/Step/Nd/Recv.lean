import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Lemmas.Nd.Recv.Deps
import LinkLayer.Lemmas.Nd.Recv.SilentAt
import LinkLayer.Lemmas.Nd.Recv.Solicited
import LinkLayer.Lemmas.Receive.Envelope
import LinkLayer.Lemmas.Receive.Octets

/-! # Link layer Neighbor Discovery receive path

This file: `discovery_spec`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link LinkLayerState
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerNdRecv

/-- Full refinement of `discovery.Link.discovery`:
* Returns `(false, s)` iff `ndwire.envelope p = ok none` (not an ND packet).
* Returns `(true, s')` with a run at `s.now.val` consuming the frame
  (`below = [.frame b]`, empty `above`/`up`/`down`), preserving `StateInv`,
  `CleanAt`, and `RsFieldsPreserved`. Every message is read, also with a full
  owed ring; a Neighbor Solicitation needs room for its answer (`hroom`). -/
theorem discovery_spec {c : _root_.Link.Calls.Config} (deps : NdRecvDeps c)
    {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (b : _root_.Link.Bytes) (f : _root_.Link.Eth.Frame)
    (srcMac : Std.Array U8 6#usize) (p : Slice U8)
    (hrec_f : _root_.Link.Eth.Receives b (.ok f))
    (hrecog : c.station.recog.Recognizes f.dst) (htag : f.tag = none)
    (hf_v6 : f.payload = .typed _root_.Link.Eth.etherTypeIPv6 (p.val.map _root_.Link.ofWire))
    (hroom : ∀ s' : ArrayLink, (s' = s ∨ discovery.Link.timers Mem s s.now = ok s') →
      ∀ env, ndwire.envelope p = ok (some env) →
      _root_.Link.byteAt (LinkLayerReceive.wireSlice p env.start.val env.end.val) 0 =
        _root_.Link.Nd.Kind.neighborSolicitation.type → s'.owed_len.val < 8) :
    ∃ handled s',
      discovery.Link.discovery Mem s s.now srcMac p = ok (handled, s') ∧
      (handled = false → ndwire.envelope p = ok none ∧ s' = s) ∧
      (handled = true →
        ∃ es q',
          Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
          es.flatMap (_root_.Link.Calls.rfc c).below = [.frame b] ∧
          es.flatMap (_root_.Link.Calls.rfc c).above = [] ∧
          es.flatMap (_root_.Link.Calls.rfc c).up = [] ∧
          es.flatMap (_root_.Link.Calls.rfc c).down = [] ∧
          (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
            (_root_.Link.Calls.rfc c).time e = some s.now.val) ∧
          (q.nd.missedDeadline = false → ¬ q.nd.Overdue c s.now.val →
            q'.nd.missedDeadline = false ∧ ¬ q'.nd.Overdue c s.now.val) ∧
          RsFieldsPreserved s s' ∧
          StateInv c s' q') := by
  have hdis_f : Link.ipv6_disabled Mem s = ok false := by
    unfold Link.ipv6_disabled
    have h1280 : 1280 ≤ s.device_mtu.val := Nat.le_trans inv.mtu_bounds.1 inv.mtu_bounds.2
    have : ¬ (s.device_mtu < nd.MIN_LINK_MTU) := by
      intro hlt; have : s.device_mtu.val < nd.MIN_LINK_MTU.val := hlt; simp [nd.MIN_LINK_MTU] at this; omega
    simp [this]
  unfold discovery.Link.discovery
  rw [hdis_f, Std.bind_ok, ite_eq_right_of_eq_false _ _ (by decide)]
  obtain ⟨o_env, henv_ok, henv_spec⟩ := LinkLayerReceive.envelope_spec p
  rw [henv_ok, Std.bind_ok]
  cases o_env with
  | none =>
    exact ⟨false, s, rfl, fun _ => ⟨rfl, rfl⟩, fun h => by cases h⟩
  | some env =>
    obtain ⟨hstart, hlt, hend, _, hsize, hpkt, hkind_some⟩ := henv_spec
    have hcarries :
        let ip : _root_.Link.Nd.IpFields :=
          { src := ip6Of env.source, dst := ip6Of env.destination,
            hopLimit := env.hop_limit.val,
            extensionHeaders := LinkLayerReceive.wireSlice p 40 env.start.val,
            securityOverhead := 0, checksumDestination := none }
        let icmp := LinkLayerReceive.wireSlice p env.start.val env.end.val
        _root_.Link.Calls.CarriesNd b f ip icmp :=
      ⟨hrec_f, htag, p.val.map _root_.Link.ofWire, hf_v6, hpkt, hkind_some⟩
    dsimp only
    by_cases hdue : s.now ≥ s.due
    · simp only [hdue, ↓reduceIte]
      have hdue_val : s.due.val ≤ s.now.val := by scalar_tac
      obtain ⟨s2, es2, q2, htim_ok, hs2_now, hrs2_a, hrs2_b, hrs2_c, hrs2_d, hrs2_e,
        hrun2, hsil2, hcl2, inv2, hquiesc2⟩ := deps.timers_spec inv hdue_val
      rw [htim_ok, Std.bind_ok]
      obtain ⟨s4, es4, q4, discovery_read_dispatch_post⟩ :=
        discovery_read_dispatch_spec deps inv2 b f p env hstart hlt hend hsize
          (hroom s2 (Or.inr htim_ok) env henv_ok)
          inv2.owed_up_len_le hquiesc2 hcarries hrecog
      have hdisp_ok := discovery_read_dispatch_post.run
      have hrun4 := discovery_read_dispatch_post.runs
      have hbel4 := discovery_read_dispatch_post.below_eq
      have hab4 := discovery_read_dispatch_post.above_nil
      have hup4 := discovery_read_dispatch_post.up_nil
      have hdn4 := discovery_read_dispatch_post.down_nil
      have htm4 := discovery_read_dispatch_post.time_ok
      have hcl4 := discovery_read_dispatch_post.clean
      have hrs24 := discovery_read_dispatch_post.preserved
      have inv4 := discovery_read_dispatch_post.inv
      simp only [lift, array_as_ref_eq, Std.bind_ok] at hdisp_ok ⊢
      have hdisp_ok' := hs2_now ▸ hdisp_ok
      refine ⟨true, s4, hdisp_ok', (fun h => by cases h), fun _ => ⟨es2 ++ es4, q4,
        runs_append hrun2 hrun4,
        by rw [List.flatMap_append, flatMap_silent_below hsil2, List.nil_append, hbel4],
        by rw [List.flatMap_append, flatMap_silent_above hsil2, List.nil_append, hab4],
        by rw [List.flatMap_append, flatMap_silent_up hsil2, List.nil_append, hup4],
        by rw [List.flatMap_append, flatMap_silent_down hsil2, List.nil_append, hdn4], ?_, ?_,
        rsFieldsPreserved_trans ⟨hrs2_a, hrs2_b, hrs2_c, hrs2_d, hrs2_e⟩ hrs24, inv4⟩⟩
      · intro e he
        rcases List.mem_append.mp he with h1 | h2
        · exact (hsil2 e h1).time_eq
        · rw [← hs2_now]; exact htm4 e h2
      · intro hnm hnod
        obtain ⟨h1, h2⟩ := hcl2 hnm hnod
        obtain ⟨h3, h4⟩ := hcl4 h1 (hs2_now.symm ▸ h2)
        exact ⟨h3, hs2_now ▸ h4⟩
    · simp only [hdue, ↓reduceIte]
      have hlt_due : s.now.val < s.due.val := by scalar_tac
      have hquiesc : TimersQuiescent s := timersQuiescent_of_lt_due inv hlt_due
      obtain ⟨s4, es4, q4, discovery_read_dispatch_post⟩ :=
        discovery_read_dispatch_spec deps inv b f p env hstart hlt hend hsize
          (hroom s (Or.inl rfl) env henv_ok) inv.owed_up_len_le hquiesc hcarries hrecog
      have hdisp_ok := discovery_read_dispatch_post.run
      have hrun4 := discovery_read_dispatch_post.runs
      have hbel4 := discovery_read_dispatch_post.below_eq
      have hab4 := discovery_read_dispatch_post.above_nil
      have hup4 := discovery_read_dispatch_post.up_nil
      have hdn4 := discovery_read_dispatch_post.down_nil
      have htm4 := discovery_read_dispatch_post.time_ok
      have hcl4 := discovery_read_dispatch_post.clean
      have hrs4 := discovery_read_dispatch_post.preserved
      have inv4 := discovery_read_dispatch_post.inv
      simp only [lift, array_as_ref_eq, Std.bind_ok] at hdisp_ok ⊢
      exact ⟨true, s4, hdisp_ok, (fun h => by cases h), fun _ =>
        ⟨es4, q4, hrun4, hbel4, hab4, hup4, hdn4, htm4, hcl4, hrs4, inv4⟩⟩

end LinkLayerNdRecv
