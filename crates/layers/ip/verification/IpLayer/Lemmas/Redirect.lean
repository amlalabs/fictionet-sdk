import IpLayer.Lemmas.Host.StaticRouteSelection
import Ipv4Decode
import IpLayer.Lemmas.Reroute
import IpLayer.Lemmas.Send.Ipv4BuiltOfWrite

/-! # What a Redirect does to the owed messages

`Rerouted` (the spec's `icmp4` step) says the owed messages stay in order, keep their octets and TOS,
and each keeps its next hop or takes a first hop of its path. `OwedFrameOk` says an owed frame's next
hop is a first hop under every routing state `PathsInv` allows; for a frame, that is its `hop4For` /
`hop6Of`. This module proves:

* `owedHop4`, `owedHop6`: an owed frame's next hop IS `hop4For` / `hop6Of` of its path;
* `ok4_of_hop`, `ok6_of_hop`: a frame whose next hop is `hop4For` / `hop6Of` under a redirect cache
  satisfies `OwedFrameOk` under that cache;
so a frame on a path the Redirect does not name keeps `OwedFrameOk` under the new cache, and a frame
moved to the first hop of its path under the new cache satisfies it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerReroute
open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerRedirect

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

theorem rerouted_refl (cfg : HostConfig) (st : HostPaths) (owed : List StackBoundary.Frame) :
    Whole.Rerouted cfg st owed owed := by
  induction owed with
  | nil => exact List.Forall₂.nil
  | cons f rest ih => exact List.Forall₂.cons ⟨rfl, rfl, Or.inl rfl⟩ ih

theorem rerouted_map (cfg : HostConfig) (st : HostPaths) (owed : List StackBoundary.Frame)
    (r : StackBoundary.Frame → StackBoundary.Frame)
    (h : ∀ f ∈ owed, (r f).bytes = f.bytes ∧ (r f).tos = f.tos ∧
      ((r f).nextHop = f.nextHop ∨ FirstHop cfg st (Whole.frameKey f) (r f).nextHop)) :
    Whole.Rerouted cfg st owed (owed.map r) := by
  induction owed with
  | nil => exact List.Forall₂.nil
  | cons f rest ih =>
    exact List.Forall₂.cons (h f List.mem_cons_self)
      (ih (fun g hg => h g (List.mem_cons_of_mem _ hg)))

/-- A 4-octet list is the octets of a `U32`. -/
theorem ex_u32 (l : List UInt8) (hl : l.length = 4) : ∃ x : U32, natBytes 4 x.val = l := by
  have hlt : beNat l 0 4 < 2 ^ 32 := by
    have := beNat_lt l 0 4
    simpa using this
  refine ⟨⟨BitVec.ofNat 32 (beNat l 0 4)⟩, ?_⟩
  have hv : (⟨BitVec.ofNat 32 (beNat l 0 4)⟩ : U32).val = beNat l 0 4 := by
    show (BitVec.ofNat 32 (beNat l 0 4)).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  rw [hv]
  exact beNat_of_wire_length l 4 hl

/-- A 16-octet list is the octets of a `U128`. -/
theorem ex_u128 (l : List UInt8) (hl : l.length = 16) : ∃ x : U128, natBytes 16 x.val = l := by
  have hlt : beNat l 0 16 < 2 ^ 128 := by
    have := beNat_lt l 0 16
    simpa using this
  refine ⟨⟨BitVec.ofNat 128 (beNat l 0 16)⟩, ?_⟩
  have hv : (⟨BitVec.ofNat 128 (beNat l 0 16)⟩ : U128).val = beNat l 0 16 := by
    show (BitVec.ofNat 128 (beNat l 0 16)).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  rw [hv]
  exact beNat_of_wire_length l 16 hl

/-- The path of an IPv4 datagram's octets, as `U32` addresses and a TOS octet. -/
theorem key4_form (b : List UInt8) (h : 20 ≤ b.length) :
    ∃ (s d : U32) (t : U8), Whole.key4 b = ⟨false, natBytes 4 s.val, natBytes 4 d.val, t.val⟩ := by
  obtain ⟨s, hs⟩ := ex_u32 (source4 b) (by unfold source4 slice; simp; omega)
  obtain ⟨d, hd⟩ := ex_u32 (destination4 b) (by unfold destination4 slice; simp; omega)
  have htos : v4Tos b < 256 := by unfold v4Tos; exact Ipv4Decode.byteAt_lt b 1
  refine ⟨s, d, ⟨BitVec.ofNat 8 (v4Tos b)⟩, ?_⟩
  unfold Whole.key4
  rw [hs, hd]
  have hv : (⟨BitVec.ofNat 8 (v4Tos b)⟩ : U8).val = v4Tos b := by
    show (BitVec.ofNat 8 (v4Tos b)).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htos]
  rw [hv]

/-- The path of an IPv6 packet's octets. -/
theorem key6_form (b : List UInt8) (h : 40 ≤ b.length) :
    ∃ dst : U128, Whole.key6 b = ⟨true, source6 b, natBytes 16 dst.val, trafficClass6 b⟩ := by
  obtain ⟨d, hd⟩ := ex_u128 (destination6 b) (by unfold destination6 slice; simp; omega)
  refine ⟨d, ?_⟩
  unfold Whole.key6
  rw [hd]

theorem key4_eq_iff (s d : U32) (t : U8) (rs rd : U32) (rt : U8) :
    (⟨false, natBytes 4 s.val, natBytes 4 d.val, t.val⟩ : PathKey) =
      ⟨false, natBytes 4 rs.val, natBytes 4 rd.val, rt.val⟩ ↔ rs = s ∧ rd = d ∧ rt = t := by
  constructor
  · intro h
    have h1 := congrArg PathKey.source h
    have h2 := congrArg PathKey.destination h
    have h3 := congrArg PathKey.tos h
    simp only at h1 h2 h3
    exact ⟨UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) h1.symm),
      UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) h2.symm),
      UScalar.eq_of_val_eq h3.symm⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

/-- The next hop of an owed IPv4 frame is the host's own choice for its path. -/
theorem owedHop4 (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (redir : Option (U32 × U32 × U8 × U32)) (st : HostPaths) (hp : PathsInv c redir st)
    (s d : U32) (t : U8) (nh : List UInt8)
    (hfh : FirstHop (hostOf c e4 e6 g4 g6) st ⟨false, natBytes 4 s.val, natBytes 4 d.val, t.val⟩ nh) :
    ∃ y, hop4For c e4 redir s d t = some y ∧ nh = natBytes 4 y.val := by
  obtain ⟨hf, hpa, hrt, hred⟩ := hp
  have hd_eq : direct (hostOf c e4 e6 g4 g6) false (natBytes 4 s.val) (natBytes 4 d.val) =
      direct4 (hostOf c e4 ⟨[], []⟩ [] []) (natBytes 4 s.val) (natBytes 4 d.val) := by
    simp only [direct]; exact direct4_indep c e4 e6 g4 g6 _ _
  have hrep : ∀ g, ¬ Replaceable (hostOf c e4 e6 g4 g6) st false g := by
    intro g hr; unfold Replaceable at hr; rw [hf] at hr; exact List.not_mem_nil hr.2.1
  unfold hop4For
  by_cases hdir : direct4 (hostOf c e4 ⟨[], []⟩ [] []) (natBytes 4 s.val) (natBytes 4 d.val) = true
  · simp only [hdir, ↓reduceIte]
    refine ⟨d, rfl, ?_⟩
    have hdt : direct (hostOf c e4 e6 g4 g6) false (natBytes 4 s.val) (natBytes 4 d.val) = true :=
      hd_eq.trans hdir
    cases hfh with
    | onLink _ => rfl
    | cached e remote _ _ => rw [hdt] at remote; exact absurd remote (by simp)
    | byDefault g remote _ _ _ => rw [hdt] at remote; exact absurd remote (by simp)
  · have hdf_b : direct4 (hostOf c e4 ⟨[], []⟩ [] []) (natBytes 4 s.val) (natBytes 4 d.val) = false :=
      Bool.eq_false_iff.mpr hdir
    have hdf : direct (hostOf c e4 e6 g4 g6) false (natBytes 4 s.val) (natBytes 4 d.val) = false :=
      hd_eq.trans hdf_b
    simp only [hdf_b, Bool.false_eq_true, ↓reduceIte]
    cases hfh with
    | onLink h => rw [hdf] at h; exact absurd h (by simp)
    | cached e _ found _ legal =>
      have hmem := List.mem_of_find?_eq_some found
      have hpred := List.find?_some found
      simp only [decide_eq_true_eq] at hpred
      rcases (hrt e hmem).2 (by rw [hpred]) with ⟨rs, rd, rt, rg, hr, hek, hegw⟩ | ⟨hne, hegw⟩
      · subst hr
        obtain ⟨h1, h2, h3⟩ := (key4_eq_iff s d t rs rd rt).mp (hpred.symm.trans hek)
        subst h1 h2 h3
        simp only [and_self, ↓reduceIte]
        have hnb := not_bcastHop4_of_legal c e4 e6 g4 g6 ⟨false, natBytes 4 rs.val, natBytes 4 rd.val, rt.val⟩ rfl hdf rg (by rw [← hegw]; exact legal)
        exact ⟨rg, by simp [gatewayHop4, hnb], hegw⟩
      · have hnb := not_bcastHop4_of_legal c e4 e6 g4 g6 ⟨false, natBytes 4 s.val, natBytes 4 d.val, t.val⟩ rfl hdf c.gateway4 (by rw [← hegw]; exact legal)
        cases redir with
        | none => simp only [hne, ↓reduceIte]; exact ⟨c.gateway4, by simp [gatewayHop4, hnb], hegw⟩
        | some q =>
          rcases q with ⟨rs, rd, rt, rg⟩
          by_cases hm : rs = s ∧ rd = d ∧ rt = t
          · obtain ⟨rfl, rfl, rfl⟩ := hm
            simp only [and_self, ↓reduceIte]
            obtain ⟨_, hst_r⟩ := hred rs rd rt rg rfl
            have he : e = ⟨⟨false, natBytes 4 rs.val, natBytes 4 rd.val, rt.val⟩, natBytes 4 rg.val⟩ :=
              Option.some.inj (found.symm.trans hst_r)
            have hnb' := not_bcastHop4_of_legal c e4 e6 g4 g6 ⟨false, natBytes 4 rs.val, natBytes 4 rd.val, rt.val⟩ rfl hdf rg (by rw [he] at legal; exact legal)
            exact ⟨rg, by simp [gatewayHop4, hnb'], by rw [he]⟩
          · simp only [hm, hne, ↓reduceIte]; exact ⟨c.gateway4, by simp [gatewayHop4, hnb], hegw⟩
    | byDefault g _ noEntry listed _ legal =>
      have hlook : st.route ⟨false, natBytes 4 s.val, natBytes 4 d.val, t.val⟩ = none := by
        cases h : st.route ⟨false, natBytes 4 s.val, natBytes 4 d.val, t.val⟩ with
        | none => rfl
        | some e => exact absurd (noEntry e h) (hrep _)
      by_cases hg : c.gateway4 = 0#u32
      · simp [defaultGateways, hostOf, RfcFormIpReading.ipHostOf, hg] at listed
      · have hgd : nh = natBytes 4 c.gateway4.val := by
          simp [defaultGateways, hostOf, RfcFormIpReading.ipHostOf, hg] at listed
          exact listed
        have hnb := not_bcastHop4_of_legal c e4 e6 g4 g6 ⟨false, natBytes 4 s.val, natBytes 4 d.val, t.val⟩ rfl hdf c.gateway4 (by rw [← hgd]; exact legal)
        cases redir with
        | none => simp only [hg, ↓reduceIte]; exact ⟨c.gateway4, by simp [gatewayHop4, hnb], hgd⟩
        | some q =>
          rcases q with ⟨rs, rd, rt, rg⟩
          have hnm : ¬ (rs = s ∧ rd = d ∧ rt = t) := by
            rintro ⟨rfl, rfl, rfl⟩
            have := (hred rs rd rt rg rfl).2
            rw [hlook] at this; cases this
          simp only [hnm, hg, ↓reduceIte]
          exact ⟨c.gateway4, by simp [gatewayHop4, hnb], hgd⟩

/-- A frame whose next hop is the host's choice under the cache `redir` is ready to leave. -/
theorem ok4_of_hop (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (redir0 redir : Option (U32 × U32 × U8 × U32)) (f : StackBoundary.Frame)
    (hf : OwedFrameOk c e4 e6 g4 g6 redir0 f)
    (hnot6 : decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = false)
    (s d : U32) (t : U8) (hk : Whole.key4 f.bytes = ⟨false, natBytes 4 s.val, natBytes 4 d.val, t.val⟩)
    (y : U32) (hy : hop4For c e4 redir s d t = some y) :
    OwedFrameOk c e4 e6 g4 g6 redir { f with nextHop := natBytes 4 y.val } := by
  unfold OwedFrameOk at hf ⊢
  obtain ⟨h1, h2, h3, _⟩ := hf
  simp only [hnot6, Bool.false_eq_true, ↓reduceIte] at h1 h3 ⊢
  refine ⟨h1, h2, h3, fun st hst => ?_⟩
  have := firstHop4_of_hop4For c e4 e6 g4 g6 redir st hst s d t
  rw [hy] at this
  rw [hk]
  exact this

/-- The next hop of an owed IPv6 frame is the host's choice for its path. -/
theorem owedHop6 (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (redir : Option (U32 × U32 × U8 × U32)) (st : HostPaths) (hp : PathsInv c redir st)
    (src : List UInt8) (dst : U128) (tc : Nat) (nh : List UInt8)
    (hfh : FirstHop (hostOf c e4 e6 g4 g6) st ⟨true, src, natBytes 16 dst.val, tc⟩ nh) :
    ∃ y, hop6Of c.gateway6 e6 dst = some y ∧ nh = natBytes 16 y.val := by
  obtain ⟨hf, hpa, hrt, hred⟩ := hp
  have hd := direct6_iff c e4 e6 g4 g6 dst
  unfold hop6Of
  by_cases hdir : dst.val / 2 ^ 120 = 255 ∨ dst.val / 2 ^ 118 = 1018 ∨
      e6.networks.any (fun cidr => (cidr.address.bv &&& mask6Of cidr.«prefix».val) ==
        (dst.bv &&& mask6Of cidr.«prefix».val)) = true
  · simp only [hdir, ↓reduceIte]
    refine ⟨dst, rfl, ?_⟩
    have hdt : direct (hostOf c e4 e6 g4 g6) true src (natBytes 16 dst.val) = true := by
      simpa [direct] using hd.mpr hdir
    cases hfh with
    | onLink _ => rfl
    | cached e remote _ _ => rw [hdt] at remote; exact absurd remote (by simp)
    | byDefault g remote _ _ _ => rw [hdt] at remote; exact absurd remote (by simp)
  · have hdf : direct (hostOf c e4 e6 g4 g6) true src (natBytes 16 dst.val) = false := by
      cases h : direct (hostOf c e4 e6 g4 g6) true src (natBytes 16 dst.val)
      · rfl
      · exact absurd (hd.mp (by simpa [direct] using h)) hdir
    simp only [hdir, ↓reduceIte]
    by_cases hg : c.gateway6 = 0#u128
    · exfalso
      cases hfh with
      | onLink h => rw [hdf] at h; exact absurd h (by simp)
      | cached e _ found _ =>
        have hmem := List.mem_of_find?_eq_some found
        have hpred := List.find?_some found
        simp only [decide_eq_true_eq] at hpred
        exact ((hrt e hmem).1 (by rw [hpred])).1 hg
      | byDefault g _ _ listed _ =>
        simp [defaultGateways, hostOf, RfcFormIpReading.ipHostOf, hg] at listed
    · simp only [hg, ↓reduceIte]
      refine ⟨c.gateway6, rfl, ?_⟩
      cases hfh with
      | onLink h => rw [hdf] at h; exact absurd h (by simp)
      | cached e _ found _ =>
        have hmem := List.mem_of_find?_eq_some found
        have hpred := List.find?_some found
        simp only [decide_eq_true_eq] at hpred
        exact ((hrt e hmem).1 (by rw [hpred])).2
      | byDefault g _ _ listed _ =>
        simp [defaultGateways, hostOf, RfcFormIpReading.ipHostOf, hg] at listed
        exact listed

/-- An IPv6 frame ready to leave under one redirect cache is ready under any other: the next hop
of an IPv6 path does not depend on the IPv4 Redirect cache. -/
theorem ok6_keep (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (redir redir' : Option (U32 × U32 × U8 × U32)) (st : HostPaths) (hp : PathsInv c redir st)
    (f : StackBoundary.Frame) (hf : OwedFrameOk c e4 e6 g4 g6 redir f)
    (his6 : decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = true) :
    OwedFrameOk c e4 e6 g4 g6 redir' f := by
  have hlen : 40 ≤ f.bytes.length := by
    have := of_decide_eq_true his6; omega
  obtain ⟨dst, hdst⟩ := key6_form f.bytes hlen
  unfold OwedFrameOk at hf ⊢
  obtain ⟨h1, h2, h3, h4⟩ := hf
  simp only [his6, ↓reduceIte] at h1 h4 ⊢
  refine ⟨h1, h2, (fun h => by cases h), fun st' hst' => ?_⟩
  obtain ⟨hfh, _⟩ := h4 st hp
  rw [hdst] at hfh ⊢
  obtain ⟨y, hy, hnh⟩ := owedHop6 c e4 e6 g4 g6 redir st hp _ dst _ _ hfh
  have := firstHop6_of_hop6 c e4 e6 g4 g6 redir' st' hst' (source6 f.bytes) dst (trafficClass6 f.bytes)
  rw [hy] at this
  rw [hnh]
  exact this

/-- An IPv4 frame keeps its place under a cache that gives its path the same first hop. -/
theorem ok4_keep (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (redir redir' : Option (U32 × U32 × U8 × U32)) (st : HostPaths) (hp : PathsInv c redir st)
    (f : StackBoundary.Frame) (hf : OwedFrameOk c e4 e6 g4 g6 redir f)
    (hnot6 : decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = false)
    (s d : U32) (t : U8) (hk : Whole.key4 f.bytes = ⟨false, natBytes 4 s.val, natBytes 4 d.val, t.val⟩)
    (hsame : hop4For c e4 redir' s d t = hop4For c e4 redir s d t) :
    OwedFrameOk c e4 e6 g4 g6 redir' f := by
  have h4 := hf
  unfold OwedFrameOk at h4
  obtain ⟨_, _, _, h4⟩ := h4
  simp only [hnot6, Bool.false_eq_true, ↓reduceIte] at h4
  obtain ⟨hfh, _⟩ := h4 st hp
  rw [hk] at hfh
  obtain ⟨y, hy, hnh⟩ := owedHop4 c e4 e6 g4 g6 redir st hp s d t _ hfh
  have := ok4_of_hop c e4 e6 g4 g6 redir redir' f hf hnot6 s d t hk y (hsame.trans hy)
  rw [← hnh] at this
  exact this

theorem ipv4Meaning_len {b : List UInt8} {sending ts : Bool} {d : Ipv4Datagram}
    (h : ipv4Meaning b sending ts = some d) : 20 ≤ b.length := by
  unfold ipv4Meaning at h
  dsimp only at h
  split at h
  · rename_i c; exact c.1
  · cases h

theorem OnPath4.congr {f f' : StackBoundary.Frame} (K : PathKey) (h : f'.bytes = f.bytes) :
    OnPath4 f' K ↔ OnPath4 f K := by
  unfold OnPath4; rw [h]

theorem hop4_replaced (c : Config) (e4 : List Cidr4) (R1 : Option (U32 × U32 × U8 × U32))
    (qs qd : U32) (qt : U8) (gw s d : U32) (t : U8)
    (h2 : ¬ (qs = s ∧ qd = d ∧ qt = t))
    (h1 : ∀ rs rd rt rg, R1 = some (rs, rd, rt, rg) → ¬ (rs = s ∧ rd = d ∧ rt = t)) :
    hop4For c e4 (some (qs, qd, qt, gw)) s d t = hop4For c e4 R1 s d t := by
  unfold hop4For
  by_cases hdir : direct4 (hostOf c e4 ⟨[], []⟩ [] []) (natBytes 4 s.val) (natBytes 4 d.val) = true
  · simp only [hdir, ↓reduceIte]
  · simp only [hdir, ↓reduceIte, h2]
    cases R1 with
    | none => rfl
    | some q =>
      rcases q with ⟨rs, rd, rt, rg⟩
      simp only [h1 rs rd rt rg rfl, ↓reduceIte]

theorem hop4_new (c : Config) (e4 : List Cidr4) (qs qd : U32) (qt : U8) (gw : U32)
    (hndir : direct4 (hostOf c e4 ⟨[], []⟩ [] []) (natBytes 4 qs.val) (natBytes 4 qd.val) = false)
    (hgw : bcastHop4 e4 gw = false) :
    hop4For c e4 (some (qs, qd, qt, gw)) qs qd qt = some gw := by
  unfold hop4For
  simp [hndir, gatewayHop4, hgw]

/-- The frame after the Redirect first returned the frames of the path it replaced (`back`: that
path and its first hop without a Redirect) to that first hop. -/
noncomputable def redir1 (back : Option (PathKey × U32)) (f : StackBoundary.Frame) :
    StackBoundary.Frame :=
  match back with
  | none => f
  | some (K, b) => rerouteFrame K (natBytes 4 b.val) f

/-- The frame after a Redirect named path `K2` for the gateway `gwB`, having first returned the frames
of the path it replaced (`back`) to that path's own first hop. -/
noncomputable def redirFrame (back : Option (PathKey × U32)) (K2 : PathKey) (gwB : List UInt8)
    (f : StackBoundary.Frame) : StackBoundary.Frame :=
  rerouteFrame K2 gwB (redir1 back f)

theorem redirFrame_bytes (back : Option (PathKey × U32)) (K2 : PathKey) (gwB : List UInt8)
    (f : StackBoundary.Frame) : (redirFrame back K2 gwB f).bytes = f.bytes := by
  unfold redirFrame redir1
  rw [rerouteFrame_bytes]
  cases back with
  | none => rfl
  | some p => rcases p with ⟨K, b⟩; exact rerouteFrame_bytes _ _ _

theorem redirFrame_tos (back : Option (PathKey × U32)) (K2 : PathKey) (gwB : List UInt8)
    (f : StackBoundary.Frame) : (redirFrame back K2 gwB f).tos = f.tos := by
  unfold redirFrame redir1
  rw [rerouteFrame_tos]
  cases back with
  | none => rfl
  | some p => rcases p with ⟨K, b⟩; exact rerouteFrame_tos _ _ _

/-- Every owed frame is ready to leave under the Redirect cache after a Redirect. -/
theorem owedOk_after_redirect (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (g4 : List U32) (g6 : List U128) (R1 : Option (U32 × U32 × U8 × U32)) (st : HostPaths)
    (hp : PathsInv c R1 st) (qs qd : U32) (qt : U8) (gw : U32)
    (hndir : direct4 (hostOf c e4 ⟨[], []⟩ [] []) (natBytes 4 qs.val) (natBytes 4 qd.val) = false)
    (hgw : bcastHop4 e4 gw = false)
    (back : Option (PathKey × U32))
    (hnone : back = none → ∀ rs rd rt rg, R1 = some (rs, rd, rt, rg) →
      (rs = qs ∧ rd = qd ∧ rt = qt))
    (hsome : ∀ K b, back = some (K, b) → ∃ rs rd rt rg, R1 = some (rs, rd, rt, rg) ∧
      ¬ (rs = qs ∧ rd = qd ∧ rt = qt) ∧
      K = ⟨false, natBytes 4 rs.val, natBytes 4 rd.val, rt.val⟩ ∧
      hop4For c e4 none rs rd rt = some b)
    (f : StackBoundary.Frame) (hf : OwedFrameOk c e4 e6 g4 g6 R1 f) :
    OwedFrameOk c e4 e6 g4 g6 (some (qs, qd, qt, gw))
      (redirFrame back ⟨false, natBytes 4 qs.val, natBytes 4 qd.val, qt.val⟩ (natBytes 4 gw.val) f) := by
  by_cases his6 : decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = true
  · have h6 : byteAt f.bytes 0 / 16 = 6 := (of_decide_eq_true his6).2
    have hnot : ∀ K, ¬ OnPath4 f K := fun K h => by have := h.2.1; omega
    have hrf : redirFrame back ⟨false, natBytes 4 qs.val, natBytes 4 qd.val, qt.val⟩
        (natBytes 4 gw.val) f = f := by
      unfold redirFrame redir1
      cases back with
      | none => exact rerouteFrame_of_not _ _ _ (hnot _)
      | some p =>
        rcases p with ⟨K, b⟩
        simp only [rerouteFrame_of_not _ _ _ (hnot _)]
    rw [hrf]
    exact ok6_keep c e4 e6 g4 g6 R1 _ st hp f hf his6
  · have hnot6 : decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = false := by simpa using his6
    obtain ⟨hmean, hnib, _⟩ := hf.2.2.1 hnot6
    obtain ⟨dg, hdg, _⟩ := hmean
    have hlen20 : 20 ≤ f.bytes.length := ipv4Meaning_len hdg
    obtain ⟨s, d, t, hk⟩ := key4_form f.bytes hlen20
    have honp : ∀ K, OnPath4 f K ↔ Whole.key4 f.bytes = K :=
      fun K => ⟨fun h => h.2.2, fun h => ⟨hlen20, hnib, h⟩⟩
    have hfh : FirstHop (hostOf c e4 e6 g4 g6) st ⟨false, natBytes 4 s.val, natBytes 4 d.val, t.val⟩
        f.nextHop := by
      have := (hf.2.2.2 st hp).1
      simp only [hnot6, Bool.false_eq_true, ↓reduceIte, hk] at this
      exact this
    by_cases hk2 : qs = s ∧ qd = d ∧ qt = t
    · obtain ⟨rfl, rfl, rfl⟩ := hk2
      have hr1 : redir1 back f = f := by
        cases back with
        | none => rfl
        | some p =>
          rcases p with ⟨K, b⟩
          obtain ⟨rs, rd, rt, rg, hR, hne, hKeq, _⟩ := hsome K b rfl
          unfold redir1
          apply rerouteFrame_of_not
          rw [honp, hk, hKeq]
          intro h
          exact hne ((key4_eq_iff _ _ _ rs rd rt).mp h)
      have hon2 : OnPath4 f ⟨false, natBytes 4 qs.val, natBytes 4 qd.val, qt.val⟩ :=
        (honp _).mpr hk
      unfold redirFrame
      rw [hr1, rerouteFrame_of _ _ _ hon2]
      exact ok4_of_hop c e4 e6 g4 g6 R1 _ f hf hnot6 qs qd qt hk gw (hop4_new c e4 qs qd qt gw hndir hgw)
    · have hnotK2 : ¬ OnPath4 f ⟨false, natBytes 4 qs.val, natBytes 4 qd.val, qt.val⟩ := by
        rw [honp, hk]
        intro h
        exact hk2 ((key4_eq_iff s d t qs qd qt).mp h)
      have hh2 : ¬ (qs = s ∧ qd = d ∧ qt = t) := hk2
      cases hbk : back with
      | none =>
        have hrf : redirFrame none ⟨false, natBytes 4 qs.val, natBytes 4 qd.val, qt.val⟩
            (natBytes 4 gw.val) f = f := by
          show rerouteFrame _ _ f = f
          exact rerouteFrame_of_not _ _ _ hnotK2
        rw [hrf]
        refine ok4_keep c e4 e6 g4 g6 R1 _ st hp f hf hnot6 s d t hk ?_
        refine hop4_replaced c e4 R1 qs qd qt gw s d t hh2 ?_
        intro rs rd rt rg hR hm
        obtain ⟨a, b', c'⟩ := hnone hbk rs rd rt rg hR
        exact hh2 ⟨a.symm.trans hm.1, b'.symm.trans hm.2.1, c'.symm.trans hm.2.2⟩
      | some p =>
        rcases p with ⟨K, b⟩
        obtain ⟨rs, rd, rt, rg, hR, hne, hKeq, hb⟩ := hsome K b hbk
        by_cases hkK : OnPath4 f K
        · have hmatch : rs = s ∧ rd = d ∧ rt = t := by
            have := (honp K).mp hkK
            rw [hk, hKeq] at this
            exact (key4_eq_iff s d t rs rd rt).mp this
          have hr1 : redirFrame (some (K, b)) ⟨false, natBytes 4 qs.val, natBytes 4 qd.val, qt.val⟩
              (natBytes 4 gw.val) f = { f with nextHop := natBytes 4 b.val } := by
            show rerouteFrame _ _ (rerouteFrame K (natBytes 4 b.val) f) = _
            rw [rerouteFrame_of _ _ _ hkK]
            apply rerouteFrame_of_not
            intro h
            exact hnotK2 ((OnPath4.congr (f := f) (f' := { f with nextHop := natBytes 4 b.val }) _ rfl).mp h)
          rw [hr1]
          obtain ⟨hrs, hrd, hrt⟩ := hmatch
          subst hrs hrd hrt
          have hsame : hop4For c e4 (some (qs, qd, qt, gw)) rs rd rt = some b := by
            rw [hop4_replaced c e4 none qs qd qt gw rs rd rt hh2 (fun _ _ _ _ h => by cases h)]
            exact hb
          exact ok4_of_hop c e4 e6 g4 g6 R1 _ f hf hnot6 rs rd rt hk b hsame
        · have hrf : redirFrame (some (K, b)) ⟨false, natBytes 4 qs.val, natBytes 4 qd.val, qt.val⟩
              (natBytes 4 gw.val) f = f := by
            show rerouteFrame _ _ (rerouteFrame K (natBytes 4 b.val) f) = f
            rw [rerouteFrame_of_not _ _ _ hkK]
            exact rerouteFrame_of_not _ _ _ hnotK2
          rw [hrf]
          refine ok4_keep c e4 e6 g4 g6 R1 _ st hp f hf hnot6 s d t hk ?_
          refine hop4_replaced c e4 R1 qs qd qt gw s d t hh2 ?_
          intro rs' rd' rt' rg' hR' hm
          rw [hR] at hR'
          have hq := Option.some.inj hR'
          simp only [Prod.mk.injEq] at hq
          obtain ⟨e1, e2, e3, _⟩ := hq
          subst e1 e2 e3
          apply hkK
          rw [honp, hk, hKeq]
          obtain ⟨h1, h2, h3⟩ := hm
          subst h1 h2 h3
          rfl

/-- The first reroute of `v4::handle_redirect`: when the Redirect replaces the cached one, the messages
owed on the path it held go back to that path's own first hop. -/
def redirStage1
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (qsrc qdst : U32) (qtos : U8) : Result (icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :=
  if (h.redirect4_set && (((h.redirect4_src != qsrc) || (h.redirect4_dst != qdst)) ||
      (h.redirect4_tos != qtos))) = true then
    do
    let o1 ← Host.next_hop4_for_at mem { h with redirect4_set := false }
      h.redirect4_src h.redirect4_dst h.redirect4_tos h.now
    match o1 with
    | none => ok h.icmp
    | some back =>
      icmp.Icmp.reroute4 mem h.icmp h.redirect4_src h.redirect4_dst h.redirect4_tos back
  else ok h.icmp

/-- What applying a redirect to the owed ring leaves: the ring `i21` after the first stage and `i22`
after the second, owing the frames rerouted (`back` is the redirect the first stage undid). -/
structure RedirectApplyPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (qsrc qdst : U32) (qtos : U8) (gw : U32)
    (i21 i22 : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (back : Option (PathKey × U32)) : Prop where
  /-- The first stage reroutes the frames of the redirect it replaces (if any). -/
  stage1_run : redirStage1 mem s.host qsrc qdst qtos = ok i21
  /-- The second stage reroutes the frames of this redirect. -/
  reroute_run : icmp.Icmp.reroute4 mem i21 qsrc qdst qtos gw = ok i22
  count_eq : i22.count = s.host.icmp.count
  size_eq : i22.size = s.host.icmp.size
  owes : Owes mem i22 (q.owed.map
    (redirFrame back ⟨false, natBytes 4 qsrc.val, natBytes 4 qdst.val, qtos.val⟩ (natBytes 4 gw.val)))
  /-- Every owed frame, rerouted, can still be sent under the new redirect. -/
  owed_ok : ∀ f ∈ q.owed, OwedFrameOk c e4 e6 g4 g6 (some (qsrc, qdst, qtos, gw))
    (redirFrame back ⟨false, natBytes 4 qsrc.val, natBytes 4 qdst.val, qtos.val⟩ (natBytes 4 gw.val) f)

/-- The two reroutes of `v4::handle_redirect` (the path the Redirect replaces goes back to its own first
hop, then the redirected path goes to the new gateway) leave the ring owing the same frames, each
ready to leave under the new Redirect cache. -/
theorem redirect_apply
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (qsrc qdst : U32) (qtos : U8) (gw : U32)
    (hndir : direct4 (hostOf c e4 ⟨[], []⟩ [] []) (natBytes 4 qsrc.val) (natBytes 4 qdst.val) = false)
    (hgw : bcastHop4 e4 gw = false) :
    ∃ (i21 i22 : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (back : Option (PathKey × U32)), RedirectApplyPost mem c e4 e6 g4 g6 s q qsrc qdst qtos gw i21 i22 back := by
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv.addr4
  have hadd : s.host.icmp.count.val + s.host.icmp.count.val ≤ Usize.max := hinv.icmpCountHalf
  -- stage 1
  obtain ⟨i21, back, hi21, hc21, hsz21, howes21, hnone, hsome⟩ : ∃ (i21 : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
      (back : Option (PathKey × U32)),
      redirStage1 mem s.host qsrc qdst qtos = ok i21 ∧
      i21.count = s.host.icmp.count ∧ i21.size = s.host.icmp.size ∧
      Owes mem i21 (q.owed.map (redir1 back)) ∧
      (back = none → ∀ rs rd rt rg, redirOf s.host = some (rs, rd, rt, rg) →
        (rs = qsrc ∧ rd = qdst ∧ rt = qtos)) ∧
      (∀ K b, back = some (K, b) → ∃ rs rd rt rg, redirOf s.host = some (rs, rd, rt, rg) ∧
        ¬ (rs = qsrc ∧ rd = qdst ∧ rt = qtos) ∧
        K = ⟨false, natBytes 4 rs.val, natBytes 4 rd.val, rt.val⟩ ∧
        hop4For c e4 none rs rd rt = some b) := by
    by_cases hrep : (s.host.redirect4_set && (((s.host.redirect4_src != qsrc) || (s.host.redirect4_dst != qdst)) ||
        (s.host.redirect4_tos != qtos))) = true
    · have hset : s.host.redirect4_set = true := by
        simp only [Bool.and_eq_true] at hrep; exact hrep.1
      have hne : ¬ (s.host.redirect4_src = qsrc ∧ s.host.redirect4_dst = qdst ∧ s.host.redirect4_tos = qtos) := by
        simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at hrep
        rintro ⟨h1, h2, h3⟩
        rcases hrep.2 with (h | h) | h
        · exact h h1
        · exact h h2
        · exact h h3
      have hR : redirOf s.host = some (s.host.redirect4_src, s.host.redirect4_dst, s.host.redirect4_tos,
          s.host.redirect4_gw) := by simp [redirOf, hset]
      have hgw4 : c.gateway4 ≠ 0#u32 :=
        (hinv.paths.2.2.2 _ _ _ _ hR).1
      obtain ⟨o1, ho1, ho1eq⟩ := ok_of_spec (next_hop4_for_at_spec mem { s.host with redirect4_set := false }
        s4 hs4 hs4le hinv.routes4Empty s.host.redirect4_src s.host.redirect4_dst s.host.redirect4_tos s.host.now
        (hinv.own_source4 _))
      have ho1' : o1 = hop4For c e4 none s.host.redirect4_src s.host.redirect4_dst s.host.redirect4_tos := by
        rw [ho1eq]
        simp only [redirOf, Bool.false_eq_true, ↓reduceIte]
        rw [hinv.cfgEq, hs4eq]
      have hsome_o1 : ∃ b, o1 = some b := by
        rw [ho1']
        unfold hop4For
        by_cases hd : direct4 (hostOf c e4 ⟨[], []⟩ [] []) (natBytes 4 s.host.redirect4_src.val)
            (natBytes 4 s.host.redirect4_dst.val) = true
        · exact ⟨s.host.redirect4_dst, by simp [hd]⟩
        · have hgw4b := (hinv.redir_usable _ _ _ _ hR).1
          exact ⟨c.gateway4, by simp [hd, hgw4, gatewayHop4, hgw4b]⟩
      obtain ⟨b, hb⟩ := hsome_o1
      obtain ⟨i21, hreroutePost⟩ := reroute4_spec mem hinv.memLaws s.host.icmp q.owed
        s.host.redirect4_src s.host.redirect4_dst s.host.redirect4_tos b hinv.owed hadd
      have hi21 := hreroutePost.run; have hc21 := hreroutePost.count_eq
      have hsz21 := hreroutePost.size_eq; have howes21 := hreroutePost.owes
      refine ⟨i21, some (⟨false, natBytes 4 s.host.redirect4_src.val, natBytes 4 s.host.redirect4_dst.val,
        s.host.redirect4_tos.val⟩, b), ?_, hc21, hsz21, ?_, (fun h => by cases h), ?_⟩
      · unfold redirStage1
        rw [ite_eq_left_iff.mpr (fun h => absurd hrep h), ho1, bind_ok, hb]
        exact hi21
      · exact howes21
      · intro K b' hK
        injection hK with hK
        simp only [Prod.mk.injEq] at hK
        obtain ⟨hK1, hb'⟩ := hK
        refine ⟨_, _, _, _, hR, hne, hK1.symm, ?_⟩
        rw [← ho1', hb, hb']
    · have hid : ∀ l : List StackBoundary.Frame, l.map (redir1 none) = l := fun l => by
        induction l with
        | nil => rfl
        | cons a t ih => simp only [List.map_cons, ih]; rfl
      refine ⟨s.host.icmp, none, by unfold redirStage1; rw [ite_eq_right_iff.mpr (fun h => absurd h hrep)], rfl, rfl, ?_, ?_,
        (fun K b h => by cases h)⟩
      · rw [hid]; exact hinv.owed
      · intro _ rs rd rt rg hR
        simp only [redirOf] at hR
        split at hR
        · rename_i hset
          cases hR
          simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, not_and, not_or, not_not] at hrep
          have := hrep hset
          exact ⟨this.1.1, this.1.2, this.2⟩
        · cases hR
  -- stage 2
  obtain ⟨i22, hreroutePost⟩ := reroute4_spec mem hinv.memLaws i21 (q.owed.map (redir1 back))
    qsrc qdst qtos gw howes21 (by rw [hc21]; exact hadd)
  have hi22 := hreroutePost.run; have hc22 := hreroutePost.count_eq
  have hsz22 := hreroutePost.size_eq; have howes22 := hreroutePost.owes
  refine ⟨i21, i22, back,
      { stage1_run := hi21, reroute_run := hi22, count_eq := by rw [hc22, hc21],
        size_eq := by rw [hsz22, hsz21], owes := ?_, owed_ok := ?_ }⟩
  · have hm : (q.owed.map (redir1 back)).map
        (rerouteFrame ⟨false, natBytes 4 qsrc.val, natBytes 4 qdst.val, qtos.val⟩ (natBytes 4 gw.val)) =
        q.owed.map (redirFrame back ⟨false, natBytes 4 qsrc.val, natBytes 4 qdst.val, qtos.val⟩ (natBytes 4 gw.val)) := by
      rw [List.map_map]; rfl
    rw [← hm]; exact howes22
  · intro f hf
    exact owedOk_after_redirect c e4 e6 g4 g6 (redirOf s.host) q.paths hinv.paths qsrc qdst qtos gw hndir hgw back
      hnone hsome f (hinv.owedOk f hf)

end IpLayerRedirect
