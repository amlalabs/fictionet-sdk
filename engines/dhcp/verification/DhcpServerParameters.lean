import DhcpServerTimers
import DhcpClientFallback
import DhcpClientGiveUp

/-! # The Host Requirements defaults of a reply

Theorems for the first functions of `selectParameters` in
`engines/dhcp/src/server/reply.rs`, one per spec function:

* `parameter_clone`: the translated `Clone` of a `Parameter` returns it.
  A reply's parameters are copies of configuration parameters, and a
  durable write copies the bindings, so the translation's own `Clone`
  is what both use.
* `has_spec`: `Codes::has` is `has`, the bit of the code.
* `host_default_spec`: `host_default` is the row of
  `ServerConfig.hostDefaults` with the code, under the configuration a
  Rust one stands for.
* `is_host_default_spec`: `is_host_default` is the test
  `(hostDefaults pool).any (· == p)` of `selectParameters`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open TableProofs (ok_of_spec)
open DhcpClient (w8 w32 value parameter has HostCorresponds filterMap_filter_of w32_broadcast_of)

namespace DhcpServer

/-! ## Clone -/

theorem vec_clone {T : Type} (inst : core.clone.Clone T) (h : ∀ x, inst.clone x = ok x)
    (v : alloc.vec.Vec T) : alloc.vec.CloneVec.clone inst v = ok v := by
  obtain ⟨s', hs, heq⟩ :=
    ok_of_spec (Slice.clone_spec (clone := inst.clone) (s := v.slice) (fun x _ => h x))
  simp only [alloc.vec.CloneVec.clone, hs, ← heq]
  simp

theorem value_clone (v : Value) : Value.Insts.CoreCloneClone.clone v = ok v := by
  cases v <;>
    simp [Value.Insts.CoreCloneClone.clone, vec_clone, BuiltinClone, lift,
      core.clone.CloneU32, core.clone.CloneU16, core.clone.CloneU8]

/-- The translated `Clone` of a `Parameter` returns it. -/
theorem parameter_clone (p : Parameter) : Parameter.Insts.CoreCloneClone.clone p = ok p := by
  simp [Parameter.Insts.CoreCloneClone.clone, value_clone, lift]

/-! ## Codes -/

/-- `Codes::has` is `has`. -/
theorem has_spec (codes : Codes) (code : U8) : Codes.has codes code = ok (has codes (w8 code)) := by
  have hlen : codes.val.length = 4 := by simp
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (U8.div_spec code (y := 64#u8) (by simp))
  obtain ⟨j, hj, hjv⟩ := ok_of_spec (U8.rem_spec code (y := 64#u8) (by simp))
  have hiv' : i.val = code.val / 64 := by rw [hiv]; rfl
  have hjv' : j.val = code.val % 64 := by rw [hjv]; rfl
  have hw : (UScalar.cast .Usize i).val = code.val / 64 := by
    rw [UScalar.cast_val_eq, hiv']; exact Nat.mod_eq_of_lt (by scalar_tac)
  have hk : (UScalar.cast .U32 j).val = code.val % 64 := by
    rw [UScalar.cast_val_eq, hjv']; exact Nat.mod_eq_of_lt (by scalar_tac)
  have hc : code.val < 256 := by scalar_tac
  have hwl : (UScalar.cast .Usize i).val < codes.length := by
    rw [hw]; simp; omega
  obtain ⟨w, hwi, hwv⟩ := ok_of_spec (Array.index_usize_spec codes (UScalar.cast .Usize i) hwl)
  obtain ⟨z, hz, hzv, -⟩ := ok_of_spec (U64.ShiftRight_spec w (UScalar.cast .U32 j)
    (by rw [hk]; omega))
  unfold Codes.has
  simp only [hi, bind_ok, lift, hj, hwi, hz, ok.injEq]
  have hcode : (w8 code).toNat = code.val := rfl
  have hget : codes.val.getD (code.val / 64) 0#u64 = w := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), hwv]
    simp [hw]
  simp only [has, hcode, hget]
  rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, ← hk, ← hzv]
  apply decide_eq_decide.mpr
  have h1 : (1#u64 : U64).val = 1 := rfl
  rw [UScalar.eq_equiv, UScalar.val_and, h1, Nat.and_one_is_mod]

/-! ## The defaults of a pool, in the spec -/

/-- The codes `subnetDefault` gives a value, in increasing order. -/
def subnetCodes : List Nat := [19, 20, 28, 30, 36, 38, 39]

theorem subnetDefault_off (ctx : DhcpHostDefaults.Context) (network mask : UInt32) (n : Nat)
    (hn : n ∉ subnetCodes) : DhcpHostDefaults.subnetDefault ctx network mask n = none := by
  simp only [subnetCodes, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hn
  have h28 : (n == 28) = false := by simp [h3]
  unfold DhcpHostDefaults.subnetDefault DhcpHostDefaults.hostRequirement
  simp only [h28, Bool.false_eq_true, ↓reduceIte]

theorem range_subnet :
    (List.range 256).filter (fun n => decide (n ∈ subnetCodes)) = subnetCodes := by
  decide +kernel

theorem defaultParameter_code (k : UInt8) (v : DhcpHostDefaults.Value) :
    (DhcpEngineSpec.defaultParameter k v).code = k := by
  cases v <;> rfl

/-- The row with code `k` of a catalog over distinct codes below 256,
filtered by a test of codes: the default of `k` when `k` is listed and
passes the test. -/
theorem find_rows (f : Nat → Option DhcpHostDefaults.Value) (g : UInt8 → Bool) (k : UInt8) :
    ∀ (L : List Nat), L.Nodup → (∀ n ∈ L, n < 256) →
      ((L.filterMap fun n => (f n).map (DhcpEngineSpec.defaultParameter (UInt8.ofNat n))).filter
          (fun q => g q.code)).find? (fun q => q.code == k) =
        if k.toNat ∈ L ∧ g k = true then (f k.toNat).map (DhcpEngineSpec.defaultParameter k)
        else none := by
  intro L
  induction L with
  | nil => intros; simp
  | cons n L ih =>
    intro hnd hb
    have ih' := ih (List.nodup_cons.mp hnd).2 (fun m hm => hb m (List.mem_cons_of_mem _ hm))
    have hn : n < 256 := hb n List.mem_cons_self
    have hnL : n ∉ L := (List.nodup_cons.mp hnd).1
    have hk : (UInt8.ofNat n == k) = decide (n = k.toNat) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, decide_eq_true_eq]
      constructor
      · intro e; rw [← e]; simp; omega
      · intro e; rw [e]; simp
    by_cases he : n = k.toNat
    · subst he
      have hof : UInt8.ofNat k.toNat = k := by simp
      have hrest : ((L.filterMap fun n => (f n).map (DhcpEngineSpec.defaultParameter
          (UInt8.ofNat n))).filter (fun q => g q.code)).find? (fun q => q.code == k) = none := by
        rw [ih']; simp [hnL]
      cases hf : f k.toNat with
      | none =>
        simp only [List.filterMap_cons, hf, Option.map_none]
        rw [hrest]; cases g k <;> simp
      | some v =>
        simp only [List.filterMap_cons, hf, Option.map_some, List.filter_cons,
          defaultParameter_code, hof]
        cases hg : g k
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hrest]; simp
        · simp [defaultParameter_code]
    · have hk' : (UInt8.ofNat n == k) = false := by rw [hk]; simp [he]
      cases hf : f n with
      | none =>
        simp only [List.filterMap_cons, hf, Option.map_none]
        rw [ih']
        simp only [List.mem_cons, Ne.symm he, false_or]
      | some v =>
        simp only [List.filterMap_cons, hf, Option.map_some, List.filter_cons,
          defaultParameter_code]
        cases g (UInt8.ofNat n)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [ih']
          simp only [List.mem_cons, Ne.symm he, false_or]
        · simp only [↓reduceIte, List.find?_cons, defaultParameter_code, hk']
          rw [ih']
          simp only [List.mem_cons, Ne.symm he, false_or]

/-- The row of `ServerConfig.hostDefaults` with code `k`: the subnet's
default of `k` when the pool exists and the server recognizes `k`. -/
theorem hostDefaults_find (c : DhcpEngineSpec.ServerConfig) (pool : Nat) (k : UInt8) :
    (c.hostDefaults pool).find? (fun q => q.code == k) =
      match c.pools[pool]? with
      | none => none
      | some p => if c.recognizesHostParameter k = true then
          (DhcpHostDefaults.subnetDefault c.hostContext p.network p.mask k.toNat).map
            (DhcpEngineSpec.defaultParameter k)
        else none := by
  unfold DhcpEngineSpec.ServerConfig.hostDefaults
  cases hp : c.pools[pool]? with
  | none => simp
  | some p =>
    simp only
    unfold DhcpEngineSpec.catalogParameters
    rw [filterMap_filter_of _ (fun n => decide (n ∈ subnetCodes)), range_subnet]
    · rw [find_rows _ _ k subnetCodes (by decide) (by decide)]
      by_cases hm : k.toNat ∈ subnetCodes
      · simp [hm]
      · rw [subnetDefault_off _ _ _ _ hm]
        simp
    · intro x _ hx
      simp only [decide_eq_false_iff_not] at hx
      simp [subnetDefault_off _ _ _ x hx]

/-! ## The defaults of a pool, in Rust -/

/-- `host_requirement` is `DhcpHostDefaults.hostRequirement` at every
code, as a parameter with that code. -/
theorem host_requirement_spec {h : HostContext} {ctx : DhcpHostDefaults.Context}
    (hh : HostCorresponds h ctx) (code : U8) :
    ∃ v, host_requirement h code = ok v ∧
      v.map (fun x => parameter ⟨code, x⟩) =
        (DhcpHostDefaults.hostRequirement ctx code.val).map
          (DhcpEngineSpec.defaultParameter (w8 code)) := by
  unfold host_requirement
  split
  all_goals try first
    | (refine ⟨_, rfl, ?_⟩; rfl)
    | (refine ⟨_, rfl, ?_⟩
       show _ = Option.map _ (some (DhcpHostDefaults.Value.seconds ctx.keepaliveInterval.val))
       rw [hh.keepalive]; rfl)
  refine ⟨_, rfl, ?_⟩
  rename_i h19 h20 h30 h36 h39 h38
  have hv : DhcpHostDefaults.hostRequirement ctx code.val = none := by
    unfold DhcpHostDefaults.hostRequirement
    split
    all_goals first
      | rfl
      | (exfalso
         rename_i hc
         first
         | exact h19 (UScalar.val_eq_imp _ _ (by rw [hc]; rfl))
         | exact h20 (UScalar.val_eq_imp _ _ (by rw [hc]; rfl))
         | exact h30 (UScalar.val_eq_imp _ _ (by rw [hc]; rfl))
         | exact h36 (UScalar.val_eq_imp _ _ (by rw [hc]; rfl))
         | exact h39 (UScalar.val_eq_imp _ _ (by rw [hc]; rfl))
         | exact h38 (UScalar.val_eq_imp _ _ (by rw [hc]; rfl)))
  rw [hv]
  rfl

theorem broadcast_address_spec (network mask : U32) :
    server.reply.broadcast_address network mask = ok (network ||| ~~~mask) := by
  unfold server.reply.broadcast_address
  simp [lift]

/-- `host_default` is the row of `ServerConfig.hostDefaults` with the
code, under the configuration a Rust one stands for. -/
theorem host_default_spec {OUT : Usize} {cfg : server.ServerConfig}
    {c : DhcpEngineSpec.ServerConfig} (hc : Corresponds OUT cfg c) (index : Usize) (code : U8) :
    ∃ v, server.reply.host_default cfg index code = ok v ∧
      v.map (fun x => parameter ⟨code, x⟩) =
        (c.hostDefaults index.val).find? (fun q => q.code == w8 code) := by
  rw [hostDefaults_find, hc.pools, List.getElem?_map]
  unfold server.reply.host_default
  by_cases hlt : index.val < cfg.pools.val.length
  · have hge : ¬ index ≥ alloc.vec.Vec.len cfg.pools := by
      rw [ge_iff_le, UScalar.le_equiv, vlen]; omega
    obtain ⟨y, hy, hyv⟩ := ok_of_spec (alloc.vec.Vec.index_usize_spec cfg.pools index hlt)
    simp only [hge, ↓reduceIte, has_spec, bind_ok, List.getElem?_eq_getElem hlt,
      Option.map_some, hc.recognizes]
    cases hb : has cfg.recognized (w8 code)
    · exact ⟨none, by simp, by simp⟩
    · simp only [↓reduceIte]
      by_cases h28 : code = 28#u8
      · subst h28
        simp only [↓reduceIte, alloc.vec.Vec.index_slice_index, hy, bind_ok,
          broadcast_address_spec]
        refine ⟨_, rfl, ?_⟩
        rw [hyv]
        simp only [Option.map_some, DhcpHostDefaults.subnetDefault, pool]
        show some (parameter ⟨28#u8, Value.Addr _⟩) = _
        simp only [parameter, value, w32_broadcast_of]
        rfl
      · simp only [h28, ↓reduceIte]
        obtain ⟨v, hv, hvv⟩ := host_requirement_spec hc.host code
        refine ⟨v, hv, ?_⟩
        rw [hvv]
        have hn : ((w8 code).toNat == 28) = false := by
          have hcode : (w8 code).toNat = code.val := rfl
          rw [hcode]
          simp only [beq_eq_false_iff_ne, ne_eq]
          intro e
          exact h28 (UScalar.val_eq_imp _ _ (by rw [e]; rfl))
        simp only [DhcpHostDefaults.subnetDefault, hn, Bool.false_eq_true, ↓reduceIte]
        rfl
  · have hge : index ≥ alloc.vec.Vec.len cfg.pools := by
      rw [ge_iff_le, UScalar.le_equiv, vlen]; omega
    have hn : cfg.pools.val[index.val]? = none := List.getElem?_eq_none (by omega)
    simp only [hge, ↓reduceIte, hn, Option.map_none]
    exact ⟨none, rfl, rfl⟩

theorem w32_inj (a b : U32) : w32 a = w32 b ↔ a = b := by
  have h := DhcpClient.w32_beq a b
  constructor
  · intro e
    rw [e, beq_self_eq_true] at h
    exact of_decide_eq_true h.symm
  · intro e; rw [e]

/-- `same_default` is the equality of a default's value with `v`, for a
value a default can have (`defaultParameter`: a flag, a 32-bit number or
an address). -/
theorem same_default_spec (dv v : Value)
    (hd : ∃ k x, parameter ⟨k, dv⟩ = DhcpEngineSpec.defaultParameter (w8 k) x) :
    server.reply.same_default dv v = ok (decide (value dv = value v)) := by
  obtain ⟨k, x, hx⟩ := hd
  cases dv <;> cases x <;> simp [parameter, value, DhcpEngineSpec.defaultParameter] at hx <;>
    cases v <;> simp [server.reply.same_default, value, w32_inj]

/-- The codes of `ServerConfig.hostDefaults` are distinct. -/
theorem hostDefaults_nodup (c : DhcpEngineSpec.ServerConfig) (pool : Nat) :
    ((c.hostDefaults pool).map (·.code)).Nodup := by
  unfold DhcpEngineSpec.ServerConfig.hostDefaults
  cases hp : c.pools[pool]? with
  | none => simp
  | some p =>
    simp only
    unfold DhcpEngineSpec.catalogParameters
    rw [filterMap_filter_of _ (fun n => decide (n ∈ subnetCodes)), range_subnet]
    · have hs : ∀ (L : List Nat) (f : Nat → Option DhcpHostDefaults.Value),
          ((L.filterMap fun n => (f n).map
            (DhcpEngineSpec.defaultParameter (UInt8.ofNat n))).map (·.code)).Sublist
            (L.map UInt8.ofNat) := by
        intro L f
        induction L with
        | nil => simp
        | cons n L ih =>
          cases hf : f n with
          | none => simpa [hf] using ih.cons _
          | some v => simpa [hf, defaultParameter_code] using ih.cons_cons (UInt8.ofNat n)
      have hn : (subnetCodes.map UInt8.ofNat).Nodup := by decide
      exact (hn.sublist (hs _ _)).sublist ((List.filter_sublist).map _)
    · intro x _ hx
      simp only [decide_eq_false_iff_not] at hx
      simp [subnetDefault_off _ _ _ x hx]

/-- Every row of `ServerConfig.hostDefaults` is a catalog default. -/
theorem hostDefaults_mem {c : DhcpEngineSpec.ServerConfig} {pool : Nat}
    {q : DhcpEngineSpec.Parameter} (h : q ∈ c.hostDefaults pool) :
    ∃ k x, q = DhcpEngineSpec.defaultParameter k x := by
  unfold DhcpEngineSpec.ServerConfig.hostDefaults at h
  cases hp : c.pools[pool]? with
  | none => simp [hp] at h
  | some p =>
    simp only [hp, List.mem_filter, DhcpEngineSpec.catalogParameters, List.mem_filterMap,
      Option.map_eq_some_iff] at h
    obtain ⟨⟨n, _, x, _, rfl⟩, _⟩ := h
    exact ⟨_, x, rfl⟩

/-- In a list with distinct codes, `q` is a member exactly when the row
with its code is `q`. -/
theorem any_eq_find (q : DhcpEngineSpec.Parameter) :
    ∀ (l : List DhcpEngineSpec.Parameter), (l.map (·.code)).Nodup →
      l.any (· == q) = (l.find? (·.code == q.code)).any (· == q) := by
  intro l
  induction l with
  | nil => simp
  | cons x l ih =>
    intro hnd
    have hx : x.code ∉ l.map (·.code) := (List.nodup_cons.mp hnd).1
    rw [List.any_cons, List.find?_cons, ih (List.nodup_cons.mp hnd).2]
    by_cases hc : x.code = q.code
    · have hnone : l.find? (·.code == q.code) = none := by
        rw [List.find?_eq_none]
        intro y hy e
        apply hx
        rw [hc, ← beq_iff_eq.mp e]
        exact List.mem_map_of_mem hy
      simp [hc, hnone]
    · have hq : (x == q) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro e; exact hc (e ▸ rfl)
      have hcb : (x.code == q.code) = false := by simpa using hc
      simp [hcb, hq]

/-- `is_host_default` is the test of `selectParameters` that leaves a
binding's parameter out: `(hostDefaults pool).any (· == p)`. -/
theorem is_host_default_spec {OUT : Usize} {cfg : server.ServerConfig}
    {c : DhcpEngineSpec.ServerConfig} (hc : Corresponds OUT cfg c) (index : Usize)
    (p : Parameter) :
    server.reply.is_host_default cfg index p =
      ok ((c.hostDefaults index.val).any (· == parameter p)) := by
  obtain ⟨v, hv, hvv⟩ := host_default_spec hc index p.code
  rw [any_eq_find _ _ (hostDefaults_nodup c index.val)]
  have hcode : (parameter p).code = w8 p.code := rfl
  rw [hcode, ← hvv]
  unfold server.reply.is_host_default
  rw [hv, bind_ok]
  cases v with
  | none => rfl
  | some d =>
    have hrow : (c.hostDefaults index.val).find? (fun q => q.code == w8 p.code) =
        some (parameter ⟨p.code, d⟩) := by rw [← hvv]; rfl
    obtain ⟨k, x, hx⟩ := hostDefaults_mem (List.mem_of_find?_eq_some hrow)
    have hk : k = w8 p.code := by
      have := congrArg DhcpEngineSpec.Parameter.code hx
      rw [defaultParameter_code] at this
      exact this.symm
    have hdef : ∃ k x, parameter ⟨k, d⟩ = DhcpEngineSpec.defaultParameter (w8 k) x :=
      ⟨p.code, x, by rw [hx, hk]⟩
    simp only [same_default_spec d p.value hdef, Option.map_some, Option.any_some]
    simp only [parameter]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, beq_iff_eq, DhcpEngineSpec.Parameter.mk.injEq, true_and]

#print axioms parameter_clone
#print axioms has_spec
#print axioms hostDefaults_find
#print axioms host_requirement_spec
#print axioms host_default_spec
#print axioms same_default_spec
#print axioms is_host_default_spec

end DhcpServer
