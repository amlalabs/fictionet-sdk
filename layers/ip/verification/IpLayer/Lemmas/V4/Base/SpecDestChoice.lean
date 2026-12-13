import IpLayer.Lemmas.Host.IsDirect4
import IpLayer.Lemmas.V4.Base.V4IcmpWriteOk

/-! # IP layer proofs: V4 Base

This file: `reply_target_forbidden_loop_spec`, `reply_target_forbidden_spec`, `on_arrival_net_loop_spec`, `on_arrival_net_spec`, `firstHop4_iff_hop4For`, `specDest_choice`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV4

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-! ## `v4.reply_target_forbidden`, `v4.on_arrival_net`, and `v4.handle_redirect` -/

private theorem reply_target_forbidden_loop_spec (len : Usize) (target : U32) (s : Slice Cidr4)
    (hle : len.val ≤ s.length) :
    ∀ (n : Nat) (k : Usize) (bad : Bool), len.val - k.val ≤ n →
      v4.reply_target_forbidden_loop len target s k bad ⦃ b =>
        b = (bad || ((s.val.take len.val).drop k.val).any
          (fun e => decide (e.«prefix».val < 31 ∧ (directed e).toNat = target.val))) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro k bad hk
    rw [v4.reply_target_forbidden_loop]
    have hge : ¬ (k < len) := by scalar_tac
    simp only [hge]
    have hnil : (s.val.take len.val).drop k.val = [] := by
      rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hle; omega
    simp [hnil]
  | succ n ih =>
    intro k bad hk
    rw [v4.reply_target_forbidden_loop]
    cases bad with
    | true => simp [WP.spec_ok]
    | false =>
      by_cases hlt : k < len
      · simp only [hlt, Bool.false_eq_true, not_false_eq_true, decide_true, Bool.and_true, ↓reduceIte]
        have hklt : k.val < s.length := by scalar_tac
        have hkl : k.val < (s.val.take len.val).length := by
          rw [List.length_take]; simp only [Slice.length] at hle; scalar_tac
        have hdrop : (s.val.take len.val).drop k.val =
            s.val[k.val] :: (s.val.take len.val).drop (k.val + 1) := by
          rw [List.drop_eq_getElem_cons hkl, List.getElem_take]
        step with Slice.index_usize_spec s k hklt as ⟨e, he⟩
        step with broadcast_of_spec e as ⟨ob, hob⟩
        cases ob with
        | none =>
          simp only [bind_ok]
          step as ⟨at1, hat1⟩
          apply WP.spec_mono (ih at1 false (by omega))
          intro b hb
          rw [hb, hdrop, List.any_cons, ← he, hat1]; simp [hob]
        | some b0 =>
          obtain ⟨hp, hbv⟩ := hob
          by_cases hbe : b0 = target
          · simp only [hbe, ↓reduceIte, bind_ok]
            step as ⟨at1, hat1⟩
            apply WP.spec_mono (ih at1 true (by omega))
            intro b hb
            have hdir : (directed e).toNat = target.val := by rw [← hbv, hbe]; rfl
            rw [hb, hdrop, List.any_cons, ← he, hat1]; simp [hp, hdir]
          · simp only [hbe, ↓reduceIte, bind_ok]
            step as ⟨at1, hat1⟩
            apply WP.spec_mono (ih at1 false (by omega))
            intro b hb
            have hdir : (directed e).toNat ≠ target.val := fun h =>
              hbe (UScalar.eq_of_val_eq (by change b0.bv.toNat = target.val; rw [hbv]; exact h))
            rw [hb, hdrop, List.any_cons, ← he, hat1]; simp [hp, hdir]
      · simp only [hlt]
        have hnil : (s.val.take len.val).drop k.val = [] := by
          rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hle; scalar_tac
        simp [hnil]

theorem reply_target_forbidden_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (s4 : Slice Cidr4)
    (hs4 : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok s4)
    (hs4le : host.v4_len.val ≤ s4.length) (hs4eq : s4.val.take host.v4_len.val = e4)
    (target : U32) :
    v4.reply_target_forbidden mem host target ⦃ b =>
      b = true ↔ v4ReplyTargetForbidden (hostAddresses (hostOf c e4 e6 g4 g6)) target.bv ⦄ := by
  unfold v4.reply_target_forbidden
  step as ⟨i24, hi24, _⟩
  step as ⟨i28, hi28, _⟩
  have h24 : i24.val = target.val / 2 ^ 24 := by rw [hi24, Nat.shiftRight_eq_div_pow]
  have h28 : i28.val = target.val / 2 ^ 28 := by rw [hi28, Nat.shiftRight_eq_div_pow]
  have hlt32 := u32_lt target
  have hdir_iff : (e4.any fun e => decide (e.«prefix».val < 31 ∧ (directed e).toNat = target.val)) = true ↔
      (hostAddresses (hostOf c e4 e6 g4 g6)).directedBroadcast target.bv := by
    show _ ↔ (hostOf c e4 e6 g4 g6).broadcast4 (natBytes 4 target.val) = true
    rw [broadcast4_hostOf_iff, List.any_eq_true]
    simp only [decide_eq_true_eq]
  by_cases hhi : (((i24 = 0#u32) || (i24 = 127#u32)) || (i28 >= 14#u32)) = true
  · simp only [hhi, ↓reduceIte, WP.spec_ok, true_iff]
    unfold v4ReplyTargetForbidden v4IsThisNetwork v4IsLoopback v4IsLimitedBroadcast v4IsMulticast v4IsClassE
    simp only [UScalar.bv_toNat]
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hhi
    rcases hhi with (h0 | h127) | h14
    · left; have : i24.val = 0 := by rw [h0]; rfl
      omega
    · right; left; have : i24.val = 127 := by rw [h127]; rfl
      omega
    · have : 14 ≤ i28.val := by scalar_tac
      by_cases hm : target.val / 2 ^ 28 = 14
      · right; right; right; right; left; omega
      · by_cases hlim : target.val = 4294967295
        · right; right; left; exact hlim
        · right; right; right; right; right
          have : target.val / 2 ^ 28 < 16 := by omega
          exact ⟨by omega, hlim⟩
  · simp only [hhi, Bool.false_eq_true, ↓reduceIte, hs4, bind_ok]
    simp only [Bool.or_eq_true, not_or, decide_eq_true_eq] at hhi
    have hne0 : target.val / 2 ^ 24 ≠ 0 := fun h => hhi.1.1 (UScalar.eq_of_val_eq (by rw [h24, h]; rfl))
    have hne127 : target.val / 2 ^ 24 ≠ 127 := fun h => hhi.1.2 (UScalar.eq_of_val_eq (by rw [h24, h]; rfl))
    have hlt14 : target.val / 2 ^ 28 < 14 := by
      have : ¬ 14 ≤ i28.val := fun h => hhi.2 (by scalar_tac)
      omega
    have hloop := reply_target_forbidden_loop_spec host.v4_len target s4 hs4le host.v4_len.val 0#usize false (by simp)
    apply WP.spec_mono hloop
    intro b hb
    rw [hb, hs4eq, show (0#usize : Usize).val = 0 from rfl]; simp only [List.drop_zero, Bool.false_or, hdir_iff]
    constructor
    · intro h; exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · unfold v4ReplyTargetForbidden v4IsThisNetwork v4IsLoopback v4IsLimitedBroadcast v4IsMulticast v4IsClassE
      simp only [UScalar.bv_toNat]
      rintro (h | h | h | h | h | h)
      · omega
      · omega
      · omega
      · exact h
      · omega
      · omega

private theorem on_arrival_net_loop_spec (len : Usize) (gw : U32) (s : Slice Cidr4)
    (hle : len.val ≤ s.length) :
    ∀ (n : Nat) (k : Usize) (hit : Bool), len.val - k.val ≤ n →
      v4.on_arrival_net_loop len gw s k hit ⦃ b =>
        b = (hit || ((s.val.take len.val).drop k.val).any
          (fun e => decide ((e.address.bv &&& maskOf e.«prefix».val) = (gw.bv &&& maskOf e.«prefix».val)))) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro k hit hk
    rw [v4.on_arrival_net_loop]
    have hge : ¬ (k < len) := by scalar_tac
    simp only [hge]
    have hnil : (s.val.take len.val).drop k.val = [] := by
      rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hle; omega
    simp [hnil]
  | succ n ih =>
    intro k hit hk
    rw [v4.on_arrival_net_loop]
    cases hit with
    | true => simp [WP.spec_ok]
    | false =>
      by_cases hlt : k < len
      · simp only [hlt, Bool.false_eq_true, not_false_eq_true, decide_true, Bool.and_true, ↓reduceIte]
        have hklt : k.val < s.length := by scalar_tac
        have hkl : k.val < (s.val.take len.val).length := by
          rw [List.length_take]; simp only [Slice.length] at hle; scalar_tac
        have hdrop : (s.val.take len.val).drop k.val =
            s.val[k.val] :: (s.val.take len.val).drop (k.val + 1) := by
          rw [List.drop_eq_getElem_cons hkl, List.getElem_take]
        step with Slice.index_usize_spec s k hklt as ⟨e, he⟩
        step with mask4_spec e.«prefix» as ⟨m, hm⟩
        simp only [lift, bind_ok]
        have heq_iff : ((e.address &&& m) = (gw &&& m)) ↔
            (e.address.bv &&& maskOf e.«prefix».val) = (gw.bv &&& maskOf e.«prefix».val) := by
          constructor
          · intro h; rw [← hm]; exact congrArg UScalar.bv h
          · intro h; exact UScalar.eq_of_val_eq (by show (e.address &&& m).bv.toNat = (gw &&& m).bv.toNat; simpa [UScalar.bv_and, hm] using congrArg BitVec.toNat h)
        let hit1 : Bool := decide ((e.address.bv &&& maskOf e.«prefix».val) = (gw.bv &&& maskOf e.«prefix».val))
        have hite : (if (e.address &&& m) = (gw &&& m) then ok true else ok false) = ok hit1 := by
          by_cases h1 : (e.address &&& m) = (gw &&& m)
          · simp [h1, hit1, heq_iff.mp h1]
          · simp [h1, hit1, mt heq_iff.mpr h1]
        rw [hite, bind_ok]
        step as ⟨at1, hat1⟩
        apply WP.spec_mono (ih at1 hit1 (by omega))
        intro b hb
        rw [hb, hdrop, List.any_cons, ← he, hat1]
        simp [hit1]
      · simp only [hlt]
        have hnil : (s.val.take len.val).drop k.val = [] := by
          rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hle; scalar_tac
        simp [hnil]

theorem on_arrival_net_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (s4 : Slice Cidr4)
    (hs4 : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok s4)
    (hs4le : host.v4_len.val ≤ s4.length) (hs4eq : s4.val.take host.v4_len.val = e4)
    (gw : U32) :
    v4.on_arrival_net mem host gw ⦃ b =>
      b = false → ¬ ∃ l, (hostOf c e4 e6 g4 g6).local4 l = true ∧
        sameNet4 (hostOf c e4 e6 g4 g6) l (natBytes 4 gw.val) = true ⦄ := by
  unfold v4.on_arrival_net
  rw [hs4, bind_ok]
  have hloop := on_arrival_net_loop_spec host.v4_len gw s4 hs4le host.v4_len.val 0#usize false (by simp)
  apply WP.spec_mono hloop
  intro b hb hbf
  rw [hb, hs4eq, show (0#usize : Usize).val = 0 from rfl, List.drop_zero, Bool.false_or] at hbf
  rintro ⟨l, hloc, hsame⟩
  rw [hostOf_local4, List.any_eq_true] at hloc
  obtain ⟨e, he, hle_eq⟩ := hloc
  simp only [beq_iff_eq] at hle_eq
  subst l
  unfold sameNet4 at hsame
  rw [hostOf_mask4] at hsame
  cases hf : e4.find? (fun x => natBytes 4 e.address.val == natBytes 4 x.address.val) with
  | none =>
    have := List.find?_eq_none.mp hf e he
    simp at this
  | some e' =>
    rw [hf] at hsame
    have he'_mem : e' ∈ e4 := List.mem_of_find?_eq_some hf
    have he'_eq : natBytes 4 e.address.val = natBytes 4 e'.address.val := by
      simpa [beq_iff_eq] using List.find?_some hf
    have haddr_eq : e.address = e'.address := UScalar.eq_of_val_eq
      (natBytes4_inj _ _ (u32_lt _) (u32_lt _) he'_eq)
    have hhit : e4.any (fun x => decide ((x.address.bv &&& maskOf x.«prefix».val) = (gw.bv &&& maskOf x.«prefix».val))) = true := by
      rw [List.any_eq_true]
      refine ⟨e', he'_mem, decide_eq_true ?_⟩
      simp only [beq_iff_eq] at hsame
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, BitVec.toNat_and, UScalar.bv_toNat, UScalar.bv_toNat, ← haddr_eq]
      have hb1 : be32 (natBytes 4 gw.val) 0 = gw.val := by
        unfold be32; rw [beNat_natBytes]; exact Nat.mod_eq_of_lt (u32_lt gw)
      have hb2 : be32 (natBytes 4 e.address.val) 0 = e.address.val := by
        unfold be32; rw [beNat_natBytes]; exact Nat.mod_eq_of_lt (u32_lt e.address)
      rw [hb1, hb2] at hsame
      exact hsame.symm
    rw [hhit] at hbf; cases hbf

/-- Under `PathsInv c redir st`, `FirstHop` on any IPv4 `PathKey` is uniquely
determined by `hop4For c e4 redir`. -/
theorem firstHop4_iff_hop4For (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) (redir : Option (U32 × U32 × U8 × U32)) (st : HostPaths)
    (hp : PathsInv c redir st) (src dst : U32) (tos : U8) (hop : List UInt8) :
    FirstHop (hostOf c e4 e6 g4 g6) st ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ hop ↔
      ∃ y, hop4For c e4 redir src dst tos = some y ∧ hop = natBytes 4 y.val := by
  constructor
  · intro hfh
    have hdir_eq : direct (hostOf c e4 e6 g4 g6) false (natBytes 4 src.val) (natBytes 4 dst.val) =
        direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) := by
      simp only [direct]; exact direct4_indep c e4 e6 g4 g6 _ _
    obtain ⟨hfl, _, hrt, hred⟩ := hp
    cases hfh with
    | onLink hhere =>
      rw [hdir_eq] at hhere
      exact ⟨dst, by unfold hop4For; simp [hhere], rfl⟩
    | cached e hrem hfound _ hlegal =>
      have hremote := hrem
      rw [hdir_eq] at hrem
      have he_mem : e ∈ st.routes := List.mem_of_find?_eq_some hfound
      have he_key : e.key = ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ := by
        have := List.find?_some hfound
        simpa [HostPaths.route, beq_iff_eq] using this
      have hre := (hrt e he_mem).2 (by rw [he_key])
      unfold hop4For; simp only [hrem, Bool.false_eq_true, ↓reduceIte]
      cases hro : redir with
      | none =>
        rcases hre with hredirect | ⟨hgnz, hgw⟩
        · obtain ⟨r⟩ := redirect_route hredirect
          exact absurd (hro.symm.trans r.redir_eq) (by simp)
        · have hnb := not_bcastHop4_of_legal c e4 e6 g4 g6 _ rfl hremote c.gateway4
            (hgw ▸ hlegal)
          exact ⟨c.gateway4, by simp [hgnz, gatewayHop4, hnb], hgw⟩
      | some r4 =>
        rcases r4 with ⟨rs, rd, rt, rg⟩
        by_cases hm : rs = src ∧ rd = dst ∧ rt = tos
        · obtain ⟨rfl, rfl, rfl⟩ := hm
          have hfr := hred rs rd rt rg hro
          rw [hfr.2] at hfound; injection hfound with heq; subst heq
          have hnb := not_bcastHop4_of_legal c e4 e6 g4 g6 _ rfl hremote rg hlegal
          exact ⟨rg, by simp [gatewayHop4, hnb], rfl⟩
        · rcases hre with hredirect | ⟨hgnz, hgw⟩
          · obtain ⟨r⟩ := redirect_route hredirect
            have hsome := hro.symm.trans r.redir_eq; have hkeq := r.key_eq
            injection hsome with htuple
            have hrs : r.rs = rs := (congrArg Prod.fst htuple).symm
            have hrd : r.rd = rd := (congrArg (fun x => x.2.1) htuple).symm
            have hrt' : r.rt = rt := (congrArg (fun x => x.2.2.1) htuple).symm
            rw [hrs, hrd, hrt'] at hkeq
            rw [he_key] at hkeq; injection hkeq with _ hsk hdk htk
            exfalso; apply hm
            exact ⟨UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) hsk.symm),
              UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) hdk.symm),
              UScalar.eq_of_val_eq htk.symm⟩
          · have hnb := not_bcastHop4_of_legal c e4 e6 g4 g6 _ rfl hremote c.gateway4
              (hgw ▸ hlegal)
            exact ⟨c.gateway4, by simp [hm, hgnz, gatewayHop4, hnb], hgw⟩
    | byDefault _ hrem hno hlist _ hlegal =>
      have hremote := hrem
      rw [hdir_eq] at hrem
      have hnotrep : ∀ x, ¬ Replaceable (hostOf c e4 e6 g4 g6) st false x := by
        intro x hr; unfold Replaceable at hr; rw [hfl] at hr; exact List.not_mem_nil hr.2.1
      have hdg : c.gateway4 ≠ 0#u32 ∧ hop = natBytes 4 c.gateway4.val := by
        unfold defaultGateways hostOf RfcFormIpReading.ipHostOf at hlist
        dsimp only at hlist
        by_cases hg0 : c.gateway4 = 0#u32
        · simp [hg0] at hlist
        · simp only [Bool.false_eq_true, ↓reduceIte, hg0, List.mem_singleton] at hlist
          exact ⟨hg0, hlist⟩
      have hnb := not_bcastHop4_of_legal c e4 e6 g4 g6 _ rfl hremote c.gateway4
        (hdg.2 ▸ hlegal)
      unfold hop4For; simp only [hrem, Bool.false_eq_true, ↓reduceIte]
      cases hro : redir with
      | none => exact ⟨c.gateway4, by simp [hdg.1, gatewayHop4, hnb], hdg.2⟩
      | some r4 =>
        rcases r4 with ⟨rs, rd, rt, rg⟩
        by_cases hm : rs = src ∧ rd = dst ∧ rt = tos
        · obtain ⟨rfl, rfl, rfl⟩ := hm
          have hfr := hred rs rd rt rg hro
          exact absurd (hno _ hfr.2) (hnotrep _)
        · exact ⟨c.gateway4, by simp [hm, hdg.1, gatewayHop4, hnb], hdg.2⟩
  · rintro ⟨y, hy, rfl⟩
    have := firstHop4_of_hop4For c e4 e6 g4 g6 redir st hp src dst tos
    rw [hy] at this
    exact this.1

/-! ## `v4.arrive` refinement -/

theorem specDest_choice (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (w : List UInt8) (hw : 20 ≤ w.length) (link : StackBoundary.LinkCast)
    (haddr : Addressed4 (hostOf c e4 e6 g4 g6) w link) (d : Ipv4Datagram) (hdm : ipv4Meaning w = some d) :
    ∃ spec, SpecDest (hostOf c e4 e6 g4 g6) false (destination4 w) spec ∧
      ((∃ a, (hostAddresses (hostOf c e4 e6 g4 g6)).ownAddress a) →
        (hostAddresses (hostOf c e4 e6 g4 g6)).ownAddress (addr4 (spec.getD []))) ∧
      (let dstBM := v4IsLimitedBroadcast d.header.dst ∨ v4IsZeroBroadcast d.header.dst ∨
        (hostAddresses (hostOf c e4 e6 g4 g6)).directedBroadcast d.header.dst ∨ v4IsMulticast d.header.dst
       ¬ dstBM ∧ ¬ v4IsThisNetwork d.header.dst → addr4 (spec.getD []) = d.header.dst) := by
  have hdl : (destination4 w).length = 4 := by simp [destination4, slice]; omega
  have hdst_d : d.header.dst = addr4 (destination4 w) := by
    unfold ipv4Meaning at hdm; dsimp only at hdm
    split at hdm
    · split at hdm
      · cases hdm
        unfold addr4 destination4
        rw [beNat_slice4]; rfl
      · cases hdm
    · cases hdm
  by_cases hbm : (broadcastTo4 (hostOf c e4 e6 g4 g6) (destination4 w) || multicast4 (destination4 w)) = true
  · cases he4 : e4 with
    | nil =>
      rw [he4] at hbm
      refine ⟨none, ?_, ?_, ?_⟩
      · unfold SpecDest; simp only [Bool.false_eq_true, ↓reduceIte, hbm]
        exact ⟨(fun _ h => by cases h), fun _ a => by simp [hostOf, RfcFormIpReading.ipHostOf]⟩
      · rintro ⟨a, ha⟩
        exfalso; simp [hostAddresses, hostOf, RfcFormIpReading.ipHostOf] at ha
      · dsimp only; intro ⟨hnbm, _⟩
        exfalso; apply hnbm
        rw [hdst_d]
        simp only [Bool.or_eq_true, broadcastTo4] at hbm
        have hnat := natBytes_addr4 (destination4 w) hdl
        rcases hbm with ((hlim | hzer) | hdir) | hmc
        · left; unfold v4IsLimitedBroadcast
          unfold limited4 at hlim; simp only [beq_iff_eq] at hlim
          have : addr4 (destination4 w) = BitVec.ofNat 32 4294967295 := by rw [hlim]; decide
          rw [this]; rfl
        · right; left; unfold v4IsZeroBroadcast
          unfold zero4 at hzer; simp only [beq_iff_eq] at hzer
          have : addr4 (destination4 w) = BitVec.ofNat 32 0 := by rw [hzer]; decide
          rw [this]; rfl
        · right; right; left
          show (hostOf c [] e6 g4 g6).broadcast4 (natBytes 4 (addr4 (destination4 w)).toNat) = true
          rw [hnat]; exact hdir
        · right; right; right; unfold v4IsMulticast
          unfold multicast4 at hmc; simp only [beq_iff_eq] at hmc
          have h0 : (addr4 (destination4 w)).toNat / 2 ^ 24 = byteAt (destination4 w) 0 := by
            have := congrArg (fun l => byteAt l 0) hnat
            rw [show byteAt (natBytes 4 (addr4 (destination4 w)).toNat) 0 = (addr4 (destination4 w)).toNat / 2 ^ 24 from by
              have hlt := (addr4 (destination4 w)).isLt; simp [natBytes, byteAt]; omega] at this
            exact this
          omega
    | cons e0 es =>
      rw [he4] at hbm
      refine ⟨some (natBytes 4 e0.address.val), ?_, ?_, ?_⟩
      · unfold SpecDest; simp only [Bool.false_eq_true, ↓reduceIte, hbm]
        refine ⟨fun a ha => ?_, (fun h => by cases h)⟩
        injection ha with ha; subst ha
        rw [local4_hostOf_iff]; exact ⟨e0, List.mem_cons_self, rfl⟩
      · intro _
        show (hostOf c (e0 :: es) e6 g4 g6).local4 (natBytes 4 (addr4 (natBytes 4 e0.address.val)).toNat) = true
        rw [addr4_natBytes e0.address, UScalar.bv_toNat]
        rw [local4_hostOf_iff]; exact ⟨e0, List.mem_cons_self, rfl⟩
      · dsimp only; intro ⟨hnbm, _⟩
        exfalso; apply hnbm
        rw [hdst_d]
        simp only [Bool.or_eq_true, broadcastTo4] at hbm
        have hnat := natBytes_addr4 (destination4 w) hdl
        rcases hbm with ((hlim | hzer) | hdir) | hmc
        · left; unfold v4IsLimitedBroadcast
          unfold limited4 at hlim; simp only [beq_iff_eq] at hlim
          have : addr4 (destination4 w) = BitVec.ofNat 32 4294967295 := by rw [hlim]; decide
          rw [this]; rfl
        · right; left; unfold v4IsZeroBroadcast
          unfold zero4 at hzer; simp only [beq_iff_eq] at hzer
          have : addr4 (destination4 w) = BitVec.ofNat 32 0 := by rw [hzer]; decide
          rw [this]; rfl
        · right; right; left
          show (hostOf c (e0 :: es) e6 g4 g6).broadcast4 (natBytes 4 (addr4 (destination4 w)).toNat) = true
          rw [hnat]; exact hdir
        · right; right; right; unfold v4IsMulticast
          unfold multicast4 at hmc; simp only [beq_iff_eq] at hmc
          have h0 : (addr4 (destination4 w)).toNat / 2 ^ 24 = byteAt (destination4 w) 0 := by
            have := congrArg (fun l => byteAt l 0) hnat
            rw [show byteAt (natBytes 4 (addr4 (destination4 w)).toNat) 0 = (addr4 (destination4 w)).toNat / 2 ^ 24 from by
              have hlt := (addr4 (destination4 w)).isLt; simp [natBytes, byteAt]; omega] at this
            exact this
          omega
  · have hbm_f : (broadcastTo4 (hostOf c e4 e6 g4 g6) (destination4 w) || multicast4 (destination4 w)) = false :=
      Bool.eq_false_iff.mpr hbm
    have hloc : (hostOf c e4 e6 g4 g6).local4 (destination4 w) = true := by
      have hd := haddr.1
      unfold destined4 at hd
      simp only [Bool.or_eq_false_iff] at hbm_f
      simp [hbm_f.1, hbm_f.2] at hd
      exact hd.2
    refine ⟨some (destination4 w), ?_, ?_, fun _ => hdst_d.symm⟩
    · unfold SpecDest; simp [hbm_f]
    · intro _
      show (hostOf c e4 e6 g4 g6).local4 (natBytes 4 (addr4 (destination4 w)).toNat) = true
      rw [natBytes_addr4 _ hdl]; exact hloc

end IpLayerV4
