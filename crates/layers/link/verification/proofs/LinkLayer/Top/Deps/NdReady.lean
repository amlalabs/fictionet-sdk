import LinkLayer.Effect.FailDueArp
import LinkLayer.Effect.ArpFrame
import LinkLayer.Effect.Arrive
import LinkLayer.Effect.Merge
import LinkLayer.Effect.RequestHeader
import LinkLayer.Effect.Arp
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.StationSend
import LinkLayer.Top.Deps.Clock
import LinkLayer.Lemmas.Nd.NowRs
import LinkLayer.Lemmas.Nd.Wire.Octets
import LinkLayer.Top.Deps.RouterAdvertisedSolicit
import LinkLayer.Top.Deps.SolicitAtInv
import Library
import LinkLayer.Lemmas.U64
import LinkLayer.Effect.Discovery.AdmitSolicited
import LinkLayer.Effect.Constants
import LinkLayer.Effect.Discovery.Host

/-! # Top-level RFC refinement proof for a host's link

This file: `write_nd_ready_preserves_solicitAtInv`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

theorem write_nd_ready_preserves_solicitAtInv {s s' : lm.State} {now : U64}
    {out out' : Slice U8} {b : Bool}
    (h : discovery.Link.write_nd_ready lm.mem s now out = ok (b, s', out'))
    (hsol : SolicitAtInv s) : SolicitAtInv s' := by
  unfold discovery.Link.write_nd_ready at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · obtain ⟨s1, _, hed, h⟩ := bind_pair_ok_elim h
    rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    rw [← h.2.1]
    obtain ⟨_, _, _, _, _, _, _, frame⟩ := LinkLayerNdWire.emit_dad_own_update hed
    rw [← frame]
    exact hsol
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    split at h
    · obtain ⟨s1, _, hen, h⟩ := bind_pair_ok_elim h
      rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      rw [← h.2.1]
      unfold discovery.Link.emit_ns at hen
      obtain ⟨_, -, hen⟩ := bind_ok_elim hen
      obtain ⟨_, -, hen⟩ := bind_ok_elim hen
      obtain ⟨_, -, hen⟩ := bind_ok_elim hen
      obtain ⟨⟨_, _, _⟩, -, hen⟩ := bind_ok_elim hen
      obtain ⟨_, -, hen⟩ := bind_ok_elim hen
      obtain ⟨_, _, -, hen⟩ := bind_pair_ok_elim hen
      obtain ⟨_, -, hen⟩ := bind_ok_elim hen
      obtain ⟨_, _, -, hen⟩ := bind_pair_ok_elim hen
      obtain ⟨_, _, -, hen⟩ := bind_pair_ok_elim hen
      obtain ⟨_, _, -, hen⟩ := bind_pair_ok_elim hen
      obtain ⟨_, -, hen⟩ := bind_ok_elim hen
      obtain ⟨_, -, hen⟩ := bind_ok_elim hen
      rw [ok.injEq, Prod.mk.injEq] at hen; rw [← hen.1]; exact hsol
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · obtain ⟨s1, _, her, h⟩ := bind_pair_ok_elim h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        rw [← h.2.1]
        unfold discovery.Link.emit_rs at her
        obtain ⟨_, -, her⟩ := bind_ok_elim her
        obtain ⟨_, -, her⟩ := bind_ok_elim her
        obtain ⟨_, -, her⟩ := bind_ok_elim her
        obtain ⟨_, -, her⟩ := bind_ok_elim her
        obtain ⟨_, _, -, her⟩ := bind_pair_ok_elim her
        obtain ⟨_, -, her⟩ := bind_ok_elim her
        obtain ⟨_, -, her⟩ := bind_ok_elim her
        obtain ⟨i, hi, her⟩ := bind_ok_elim her
        have hi_val : i.val = s.nd.solicitations.val + 1 := by
          have h1 : (1#u8).val = 1 := rfl
          have hle : s.nd.solicitations.val + (1#u8).val ≤ U8.max := by
            by_contra hgt
            have hlt_s : s.nd.solicitations.val < 256 := by
              have hb := s.nd.solicitations.hBounds
              simp only [UScalarTy.numBits] at hb; omega
            have hmax : U8.max = 255 := by
              simp [U8.max, UScalarTy.numBits, U8.numBits]
            have hs255 : s.nd.solicitations = 255#u8 :=
              UScalar.eq_of_val_eq (by change s.nd.solicitations.val = 255; omega)
            rw [hs255] at hi
            have h255 : (255#u8 : U8) + 1#u8 = fail .integerOverflow := by
              change UScalar.add 255#u8 1#u8 = fail .integerOverflow
              simp [UScalar.add, UScalar.tryMk, UScalar.tryMkOpt, UScalarTy.numBits]
            rw [h255] at hi; simp at hi
          obtain ⟨i', hi', hi'v⟩ := LinkStationSend.ok_of_spec (U8.add_spec hle)
          rw [hi, ok.injEq] at hi'; subst hi'; omega
        obtain ⟨_, i1, hi1, her⟩ := bind_pair_ok_elim her
        obtain ⟨_, -, her⟩ := bind_ok_elim her
        rw [ok.injEq, Prod.mk.injEq] at her; rw [← her.1]
        split at hi1
        · rename_i hlt3
          obtain ⟨i2, hi2, hi1⟩ := bind_ok_elim hi1
          obtain ⟨i3, hi3, hi1⟩ := bind_ok_elim hi1
          rw [ok.injEq, Prod.mk.injEq] at hi1
          have hi1_eq : i1 = i3 := hi1.2.symm
          have hi2_val : i2.val = min U64.max (now.val + 4000) := by
            simp only [lift, ok.injEq] at hi2; subst hi2
            have h4000 : nd.RTR_SOLICITATION_INTERVAL_MS.val = 4000 := by
              simp [LinkEffect.rtr_solicitation_interval_ms_eq]
            simpa [h4000] using Library.u64_saturating_add_val now nd.RTR_SOLICITATION_INTERVAL_MS
          have hi3_val : i3.val = activeAt (now.val + 4000) := by
            unfold discovery.active_at at hi3
            have hmax := u64_max_val; have hnat := u64_max_nat
            split at hi3
            · rename_i heq
              obtain ⟨m1, hm1, hm1v⟩ := LinkStationSend.ok_of_spec
                (U64.sub_spec (x := core.num.U64.MAX) (y := 1#u64) (by rw [hmax]; have : (1#u64).val = 1 := rfl; omega))
              rw [hm1, ok.injEq] at hi3; subst hi3
              have hi2_max : i2.val = U64.max := by rw [heq, hmax]
              unfold activeAt; have : (1#u64).val = 1 := rfl; omega
            · rename_i hne
              rw [ok.injEq] at hi3; subst hi3
              have hne_v : i2.val ≠ U64.max := fun e => hne (UScalar.eq_of_val_eq (by rw [e, hmax]))
              have hlt : i2.val < U64.max := by have := i2.hBounds; simp [UScalarTy.numBits] at *; omega
              unfold activeAt; omega
          have hlt3_nat : i.val < 3 := by
            have h3 : nd.MAX_RTR_SOLICITATIONS.val = 3 := by simp [LinkEffect.max_rtr_solicitations_eq]
            have : i.val < nd.MAX_RTR_SOLICITATIONS.val :=
              of_decide_eq_true (Bool.and_eq_true_iff.mp hlt3).2
            omega
          intro _; right
          exact ⟨by dsimp only; omega, hlt3_nat, now, rfl, by dsimp only; rw [hi1_eq]; exact hi3_val⟩
        · rw [ok.injEq, Prod.mk.injEq] at hi1
          intro hc; exact absurd hi1.2.symm hc
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        rw [← h.2.1]; exact hsol

theorem arrive_preserves_solicitAtInv {s s' : lm.State} {now : U64}
    {below : fictionet_interface_frames.Wire (Slice U8)}
    {a : fictionet_core.layer.Arrival (fictionet_interface_packets.ToIp (Slice U8))
      fictionet_interface_frames.Device}
    (h : lm.takes.arrive s now below = ok (a, s'))
    (hmed : s.medium = .Ethernet) (hsol : SolicitAtInv s) :
    SolicitAtInv s' := by
  have hlearn_rs : ∀ (st st' : lm.State) (addr : U32) (lk : Std.Array U8 6#usize) (t : U64)
      (ins : Insert) (ann : Announced) (b : Bool),
      Link.merge lm.mem st addr lk t ins ann = ok (b, st') → rsFields st'.nd = rsFields st.nd := by
    intro st st' addr lk t ins ann b hl
    rw [((LinkEffect.merge_effect lm.mem st addr lk t ins ann b st').mp hl).frame]
  have harp_rs : ∀ (st st' : lm.State) (t : U64) (p : Slice U8),
      Link.arp lm.mem st t p = ok st' → rsFields st'.nd = rsFields st.nd := by
    intro st st' t p ha
    cases (LinkEffect.arp_effect lm.mem st t p st').mp ha with
    | undecoded _ => rfl
    | refused _ _ _ _ => rfl
    | unaddressed _ _ _ _ _ => rfl
    | badSender _ _ => rfl
    | groupSender _ _ _ _ _ => rfl
    | groupTarget _ _ _ _ _ _ => rfl
    | elsewhere _ _ _ _ _ _ merge _ => exact hlearn_rs _ _ _ _ _ _ _ _ merge
    | @toUs _ _ _ _ _ _ _ s1 s2 _ _ _ _ _ _ _ merge _ add answer =>
      have h1 := hlearn_rs _ _ _ _ _ _ _ _ merge
      have h3 : rsFields s2.nd = rsFields s1.nd := by
        cases add with
        | merged => rfl
        | added learn => exact hlearn_rs _ _ _ _ _ _ _ _ learn
      cases answer with
      | request _ owe => exact (owe_now_rs owe).2.trans (h3.trans h1)
      | other _ _ => exact h3.trans h1
  have hfd_rs : ∀ (st st' : lm.State) (at' : Usize),
      discovery.Link.found_duplicate lm.mem st at' = ok st' → rsFields st'.nd = rsFields st.nd := by
    intro st st' at' hfd
    unfold discovery.Link.found_duplicate at hfd
    obtain ⟨_, -, hfd⟩ := bind_ok_elim hfd
    obtain ⟨_, -, hfd⟩ := bind_ok_elim hfd
    obtain ⟨⟨_, _⟩, -, hfd⟩ := bind_ok_elim hfd
    obtain ⟨⟨_, _⟩, -, hfd⟩ := bind_ok_elim hfd
    obtain ⟨⟨_, _⟩, -, hfd⟩ := bind_ok_elim hfd
    obtain ⟨⟨_, _⟩, -, hfd⟩ := bind_ok_elim hfd
    obtain ⟨_, -, hfd⟩ := bind_ok_elim hfd
    obtain ⟨_, st1, how, hfd⟩ := bind_pair_ok_elim hfd
    obtain ⟨_, -, hfd⟩ := bind_ok_elim hfd
    rw [ok.injEq] at hfd; rw [← hfd]
    simpa [rsFields] using (owe_up_now_rs how).2
  have hsol_step : ∀ (st st' : lm.State) (t : U64) (env : ndwire.Envelope) (tgt : U128)
      (read : ndwire.Read),
      discovery.Link.solicited lm.mem st t env tgt read = ok st' →
      SolicitAtInv st → SolicitAtInv st' := by
    intro st st' t env tgt read hs hso
    unfold discovery.Link.solicited at hs
    simp -zeta only [↓LinkLayerState.host_bind] at hs
    obtain ⟨_, -, hs⟩ := bind_ok_elim hs
    split at hs
    · rw [ok.injEq] at hs; rw [← hs]; exact hso
    · obtain ⟨_, -, hs⟩ := bind_ok_elim hs
      obtain ⟨_, -, hs⟩ := bind_ok_elim hs
      obtain ⟨_, _, -, hs⟩ := bind_pair_ok_elim hs
      split at hs
      · obtain ⟨_, -, hs⟩ := bind_ok_elim hs
        obtain ⟨_, -, hs⟩ := bind_ok_elim hs
        split at hs
        · exact solicitAtInv_of_rsFields (by simpa [rsFields] using hfd_rs _ _ _ hs) hso
        · rw [ok.injEq] at hs; rw [← hs]; exact hso
      · obtain ⟨_, -, hs⟩ := bind_ok_elim hs
        split at hs
        · have oweFields : ∀ (base after : lm.State) (out : ndwire.NdOut) (wrote : Bool),
              discovery.Link.owe_nd lm.mem base out = ok (wrote, after) →
              rsFields after.nd = rsFields base.nd := by
            intro base after out wrote run
            unfold discovery.Link.owe_nd at run
            obtain ⟨_, -, run⟩ := bind_ok_elim run
            split at run
            · exact (owe_now_rs run).2
            · rw [ok.injEq, Prod.mk.injEq] at run
              rw [← run.2]
          have appended : ∀ (base : lm.State) (out : ndwire.NdOut),
              SolicitAtInv base →
              (do let (_, updated) ← discovery.Link.owe_nd lm.mem base out; ok updated) = ok st' →
              SolicitAtInv st' := by
            intro base out solicit run
            obtain ⟨_, after, wrote, run⟩ := bind_pair_ok_elim run
            rw [← ok.injEq.mp run]
            exact solicitAtInv_of_rsFields (oweFields base after out _ wrote) solicit
          obtain ⟨b_adm, base, hadm, hs⟩ := bind_pair_ok_elim hs
          have baseInv : SolicitAtInv base := by
            cases (LinkEffect.admit_solicited_effect lm.mem _ _ b_adm base).mp hadm with
            | run _ prune _ =>
              cases prune with
              | pruned _ run => exact (prune_owed_now_solicit run).2 hso
              | spare => exact hso
          cases b_adm with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hs
            rw [← hs]
            exact baseInv
          | true =>
            simp only [↓reduceIte] at hs
            obtain ⟨_, -, hs⟩ := bind_ok_elim hs
            obtain ⟨_, -, hs⟩ := bind_ok_elim hs
            obtain ⟨s1, applied, hs⟩ := bind_ok_elim hs
            have hso1 : SolicitAtInv s1 := solicitAtInv_of_rsFields (apply6_now_rs applied).2 baseInv
            obtain ⟨_, -, hs⟩ := bind_ok_elim hs
            obtain ⟨o1, -, hs⟩ := bind_ok_elim hs
            cases o1 with
            | none =>
              rw [ok.injEq] at hs
              rw [← hs]
              exact hso1
            | some _ =>
              dsimp only at hs
              obtain ⟨_, -, hs⟩ := bind_ok_elim hs
              split at hs <;> exact appended s1 _ hso1 hs
        · rw [ok.injEq] at hs; rw [← hs]; exact hso
  have hadv_step : ∀ (st st' : lm.State) (t : U64) (tgt : U128) (fl : Bool × Bool × Bool)
      (tlla : Option (Std.Array U8 6#usize)),
      discovery.Link.advertised lm.mem st t tgt fl tlla = ok st' → rsFields st'.nd = rsFields st.nd := by
    intro st st' t tgt fl tlla ha
    unfold discovery.Link.advertised at ha
    obtain ⟨_, -, ha⟩ := bind_ok_elim ha
    split at ha
    · obtain ⟨_, -, ha⟩ := bind_ok_elim ha
      obtain ⟨_, -, ha⟩ := bind_ok_elim ha
      obtain ⟨_, _, -, ha⟩ := bind_pair_ok_elim ha
      split at ha
      · exact hfd_rs st st' _ ha
      · obtain ⟨_, -, ha⟩ := bind_ok_elim ha
        split at ha
        · rw [ok.injEq] at ha; rw [← ha]
        · obtain ⟨_, -, ha⟩ := bind_ok_elim ha
          obtain ⟨_, _, -, ha⟩ := bind_pair_ok_elim ha
          obtain ⟨_, -, ha⟩ := bind_ok_elim ha
          exact (apply6_now_rs ha).2
    · obtain ⟨_, -, ha⟩ := bind_ok_elim ha
      obtain ⟨_, _, -, ha⟩ := bind_pair_ok_elim ha
      obtain ⟨_, -, ha⟩ := bind_ok_elim ha
      exact (apply6_now_rs ha).2
  have hred_step : ∀ (st st' : lm.State) (t : U64) (tgt dst : U128)
      (tlla : Option (Std.Array U8 6#usize)),
      discovery.Link.redirected lm.mem st t tgt dst tlla = ok st' → rsFields st'.nd = rsFields st.nd := by
    intro st st' t tgt dst tlla hr
    unfold discovery.Link.redirected at hr
    rw [LinkLayerState.host_does] at hr
    obtain ⟨_, -, hr⟩ := bind_ok_elim hr
    obtain ⟨_, -, hr⟩ := bind_ok_elim hr
    obtain ⟨s1, ha1, hr⟩ := bind_ok_elim hr
    obtain ⟨n2, hsd, hr⟩ := bind_ok_elim hr
    rw [ok.injEq] at hr; rw [← hr]
    exact (set_dest_rs hsd).trans (apply6_now_rs ha1).2
  have hra_step : ∀ (st st' : lm.State) (t : U64) (env : ndwire.Envelope) (rd : ndwire.Read),
      discovery.Link.router_advertised lm.mem st t env rd = ok st' →
      SolicitAtInv st → SolicitAtInv st' := by
    intro st st' t env rd hra hso
    exact router_advertised_solicitAtInv hra hso
  have hdisc_step : ∀ (st st' : lm.State) (t : U64) (fr : Std.Array U8 6#usize) (p : Slice U8) (b : Bool),
      discovery.Link.discovery lm.mem st t fr p = ok (b, st') → SolicitAtInv st → SolicitAtInv st' := by
    intro st st' t fr p b hd hso
    have hread_branch : ∀ (st0 : lm.State) (env : ndwire.Envelope),
        SolicitAtInv st0 →
        (do
          let b0 ← nd.Nd.listens lm.mem st0.nd env.destination
          let b1 ← nd.is_multicast env.source
          if ((¬ b0) || (env.source = 1#u128)) || b1 then ok (true, st0)
          else do
            let s4 ← nd.Nd.owned lm.mem st0.nd
            let s5 ← lift (Array.to_slice st0.nd.dests)
            let s6 ← lm.mem.coreconvertAsRefSelf_Neighbours6SliceNeighbour6Inst.as_ref st0.nd.cache
            let s7 ← lm.mem.coreconvertAsRefSelf_Routers6SliceRouter6Inst.as_ref st0.nd.routers
            let o1 ← ndwire.read p env s4 s5 s6 s7 st0.device_mtu
            match o1 with
            | none => ok (true, st0)
            | some read => do
              let st4 ← if st0.owed_len > 0#usize then discovery.Link.expire_anycast_owed lm.mem st0 t else ok st0
              match read.header with
              | .RouterSolicitation => ok (true, st4)
              | .RouterAdvertisement _ _ _ _ _ _ => do let st5 ← discovery.Link.router_advertised lm.mem st4 t env read; ok (true, st5)
              | .NeighborSolicitation target => do let st5 ← discovery.Link.solicited lm.mem st4 t env target read; ok (true, st5)
              | .NeighborAdvertisement router solicited overrides target => do let st5 ← discovery.Link.advertised lm.mem st4 t target (router, solicited, overrides) read.tlla; ok (true, st5)
              | .Redirect target destination => do let st5 ← discovery.Link.redirected lm.mem st4 t target destination read.tlla; ok (true, st5)) = ok (b, st') →
        SolicitAtInv st' := by
      intro st0 env hso0 hrb
      obtain ⟨_, -, hrb⟩ := bind_ok_elim hrb
      obtain ⟨_, -, hrb⟩ := bind_ok_elim hrb
      split at hrb
      · rw [ok.injEq, Prod.mk.injEq] at hrb; rw [← hrb.2]; exact hso0
      · obtain ⟨_, -, hrb⟩ := bind_ok_elim hrb
        obtain ⟨_, -, hrb⟩ := bind_ok_elim hrb
        obtain ⟨_, -, hrb⟩ := bind_ok_elim hrb
        obtain ⟨_, -, hrb⟩ := bind_ok_elim hrb
        obtain ⟨o1, -, hrb⟩ := bind_ok_elim hrb
        cases o1 with
        | none => rw [ok.injEq, Prod.mk.injEq] at hrb; rw [← hrb.2]; exact hso0
        | some rd =>
          dsimp only at hrb
          obtain ⟨st4, hst4, hrb⟩ := bind_ok_elim hrb
          have hso4 : SolicitAtInv st4 := by
            split at hst4
            · exact solicitAtInv_of_rsFields (expire_anycast_owed_now_rs hst4).2 hso0
            · rw [ok.injEq] at hst4; rw [← hst4]; exact hso0
          cases hh : rd.header with
          | RouterSolicitation => rw [hh] at hrb; rw [ok.injEq, Prod.mk.injEq] at hrb; rw [← hrb.2]; exact hso4
          | RouterAdvertisement _ _ _ _ _ _ =>
            rw [hh] at hrb; obtain ⟨st5, h5, hrb⟩ := bind_ok_elim hrb
            rw [ok.injEq, Prod.mk.injEq] at hrb; rw [← hrb.2]; exact hra_step st4 st5 t env rd h5 hso4
          | NeighborSolicitation target =>
            rw [hh] at hrb; obtain ⟨st5, h5, hrb⟩ := bind_ok_elim hrb
            rw [ok.injEq, Prod.mk.injEq] at hrb; rw [← hrb.2]; exact hsol_step st4 st5 t env target rd h5 hso4
          | NeighborAdvertisement router solicited overrides target =>
            rw [hh] at hrb; obtain ⟨st5, h5, hrb⟩ := bind_ok_elim hrb
            rw [ok.injEq, Prod.mk.injEq] at hrb; rw [← hrb.2]
            exact solicitAtInv_of_rsFields (hadv_step st4 st5 t target (router, solicited, overrides) rd.tlla h5) hso4
          | Redirect target destination =>
            rw [hh] at hrb; obtain ⟨st5, h5, hrb⟩ := bind_ok_elim hrb
            rw [ok.injEq, Prod.mk.injEq] at hrb; rw [← hrb.2]
            exact solicitAtInv_of_rsFields (hred_step st4 st5 t target destination rd.tlla h5) hso4
    unfold discovery.Link.discovery at hd
    obtain ⟨_, -, hd⟩ := bind_ok_elim hd
    split at hd
    · rw [ok.injEq, Prod.mk.injEq] at hd; rw [← hd.2]; exact hso
    · obtain ⟨o, -, hd⟩ := bind_ok_elim hd
      cases o with
      | none => rw [ok.injEq, Prod.mk.injEq] at hd; rw [← hd.2]; exact hso
      | some env =>
        dsimp only at hd
        obtain ⟨after, timed, hd⟩ := bind_ok_elim hd
        rw [host_bind] at hd
        simp only [Bool.false_eq_true, ↓reduceIte] at hd
        rw [Library.bind_ok_pair] at hd
        simp only [Bool.or_false, Std.bind_ok, ignores_router_solicitation] at hd
        have solicit : SolicitAtInv after := by
          split at timed
          · exact (timers_now_solicit timed).2 hso
          · rw [← ok.injEq.mp timed]
            exact hso
        exact hread_branch after env solicit hd
  have hclient_step : ∀ (s1 final : lm.State) answer source kind cast bytes,
      Link.client lm.mem s1 source kind cast bytes = ok (answer, final) →
      SolicitAtInv s1 → SolicitAtInv final := by
    intro s1 final answer source kind cast bytes h hso1
    unfold Link.client at h
    obtain ⟨own, -, h⟩ := bind_ok_elim h
    split at h
    · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact hso1
    obtain ⟨o, -, h⟩ := bind_ok_elim h
    cases o with
    | none =>
      dsimp only at h
      split at h
      · obtain ⟨s2, haf, h⟩ := bind_ok_elim h
        rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
        exact LinkEffect.arp_frame_preserves hso1
          (fun prior timed => (timers_now_solicit timed).2 prior)
          (fun prior pruned => (prune_owed_now_solicit pruned).2 prior)
          (fun prior received => solicitAtInv_of_rsFields (harp_rs _ _ _ _ received) prior) haf
      · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact hso1
    | some inp =>
      dsimp only at h
      split at h
      · obtain ⟨_, -, h⟩ := bind_ok_elim h
        split at h
        · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact hso1
        · obtain ⟨b, s2, hdisc, h⟩ := bind_pair_ok_elim h
          split at h <;> (rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact hdisc_step s1 s2 _ _ _ b hdisc hso1)
      · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact hso1
  change Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive lm.mem s now below = ok (a, s') at h
  have hs_eth : ({ s with medium := .Ethernet } : lm.State) = s := by
    cases s; simp only at hmed; subst hmed; rfl
  cases (LinkEffect.arrive_effect lm.mem s now below (a, s')).mp h with
  | overLimitIp _ hm => exact absurd (hm.symm.trans hmed) (fun h => by cases h)
  | ip _ hm => exact absurd (hm.symm.trans hmed) (fun h => by cases h)
  | @overLimitEth now1 _ htime _ hadv _ =>
    simp only [call_time_eq, ok.injEq] at htime
    subst htime
    rw [hs_eth, advance_spec, callNow_callNow, ok.injEq] at hadv
    rw [← hadv]
    exact hsol
  | @fast4 now1 _ _ htime _ hadv _ _ _ =>
    simp only [call_time_eq, ok.injEq] at htime
    subst htime
    rw [hs_eth, advance_spec, callNow_callNow, ok.injEq] at hadv
    rw [← hadv]
    exact hsol
  | @short now1 s1 _ htime _ hadv _ _ _ hshort =>
    simp only [call_time_eq, ok.injEq] at htime
    subst htime
    rw [hs_eth, advance_spec, callNow_callNow, ok.injEq] at hadv
    have hso1 : SolicitAtInv s1 := by rw [← hadv]; exact hsol
    rcases LinkEffect.arrive_short_client_or_drop hshort with same | ⟨_, _, _, _, client⟩
    · have sameState : s' = s1 := congrArg Prod.snd same
      rw [sameState]
      exact hso1
    · exact hclient_step _ _ _ _ _ _ _ client hso1
  | @eth now1 s1 _ htime _ hadv _ heth =>
    simp only [call_time_eq, ok.injEq] at htime
    subst htime
    rw [hs_eth, advance_spec, callNow_callNow, ok.injEq] at hadv
    have hso1 : SolicitAtInv s1 := by rw [← hadv]; exact hsol
    cases heth with
    | decodeErr => exact hso1
    | tagged => exact hso1
    | otherUnicast => exact hso1
    | llc => exact hso1
    | client _ _ _ _ _ _ _ h => exact hclient_step _ _ _ _ _ _ _ h hso1

theorem request_header_now_eq {s s' : lm.State}
    {o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (h : Link.request_header lm.mem s = ok (o, s')) : s'.now = s.now := by
  rcases (LinkEffect.request_header_effect lm.mem s o s').mp h with ⟨before⟩ | ⟨due, fail, scan⟩
  · rfl
  · have time := (LinkEffect.fail_due_arp_keeps_parts lm.mem fail).now
    rw [scan.frame]
    exact time

end LinkLayerTop
