import DhcpEngineServerHostReq

/-! # The parameter choice (`select::choice`, RFC 2131 section 4.3.1)

`choice_spec`: for a client on pool row `p` (the spec's subnet of the
client's network), whose request is the spec's `m`, with the binding
parameters `prm` of the spec's binding, `choice` holds exactly the value
`ServerConfig.choices` gives for the code: for a requested code
`configured <|> hostReq`, else `later`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerDraft DhcpServerReplyCfg DhcpServerPicks DhcpServerReplyMsg
  DhcpServerHostReq DhcpServerStep

namespace DhcpServerChoice

/-- The picks whose value can be read: a configured span inside `values`,
a stored value inside the binding's 308 octets, a default of at most four
octets. -/
def PickOk (c : server.config.Config) : server.select.Pick → Prop
  | .Nothing => True
  | .Configured sp => SpanIn c.values sp
  | .Stored st ln => st.val + ln.val ≤ 308
  | .Inline ln _ => ln.val ≤ 4

/-- What a choice is made from: a sound configuration, pool row `p` the
spec's subnet of `net`, the client's key and request the spec's, and the
binding parameters `prm` the spec's `binding`. -/
structure Sel (c : server.config.Config) (p : Usize) (k : server.Key)
    (r : server.request.Request) (j : Slice U8) (prm : server.Params) (m : Dhcp.Message)
    (net : Dhcp.IPv4) (binding : Option Dhcp.Binding) : Prop where
  cfg : CfgOk c
  pool : p.val < c.pools.val.length
  net : (specCfg c).subnetOf net = ip (c.pools.val[p.val]'pool).network
  key : keyOf k = m.key
  keyLen : k.length.val ≤ 255
  req : ReqOf r m j.val
  requests : ∀ code, server.request.Request.requests r j code = ok (m.requests (oct code))
  bind : ∀ code, (binding.bind fun b => b.params code) = paramsOf prm code
  count : prm.count.val ≤ 154
  stored : ∀ e ∈ prm.entries.val.take prm.count.val, e.start.val + e.length.val ≤ 308

/-- The value the spec's rules choose for `code` (the one member of
`ServerConfig.choices`). -/
def wantOf (c : server.config.Config) (binding : Option Dhcp.Binding) (net : Dhcp.IPv4)
    (m : Dhcp.Message) (code : UInt8) : Option Dhcp.Bytes :=
  if m.requests code then
    ((specCfg c).configured binding net m code <|> (specCfg c).hostReq net code)
  else (specCfg c).later binding net m code

theorem wantOf_choices (c : server.config.Config) (binding : Option Dhcp.Binding)
    (net : Dhcp.IPv4) (m : Dhcp.Message) (code : UInt8) :
    wantOf c binding net m code ∈ (specCfg c).choices binding net m code := by
  unfold wantOf Dhcp.ServerConfig.choices
  split <;> simp

/-! ## Lists and options -/

theorem find?_congr {α : Type} (l : List α) (p q : α → Bool) (h : ∀ x ∈ l, p x = q x) :
    l.find? p = l.find? q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.find?_cons, List.find?_cons, h a List.mem_cons_self,
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem find?_mem {α : Type} (l : List α) (p : α → Bool) (x : α) (h : l.find? p = some x) :
    x ∈ l := List.mem_of_find?_eq_some h

theorem orElse_assoc {α : Type} (x y z : Option α) :
    ((x <|> y) <|> z) = (x <|> (y <|> z)) := by
  cases x <;> rfl

theorem map_orElse {α β : Type} (f : α → β) (x y : Option α) :
    (x <|> y).map f = (x.map f <|> y.map f) := by
  cases x <;> rfl

theorem pickBytes_firstPick {α : Type} (c : server.config.Config) (prm : server.Params)
    (l : List α) (pr : α → Bool) (v : α → server.config.Span) :
    pickBytes c prm (firstPick l pr v) = (l.find? pr).map (fun r => spanList c.values.val (v r)) := by
  unfold firstPick
  cases l.find? pr <;> rfl

theorem pickOk_firstPick {α : Type} (c : server.config.Config) (l : List α) (pr : α → Bool)
    (v : α → server.config.Span) (h : ∀ r ∈ l, SpanIn c.values (v r)) :
    PickOk c (firstPick l pr v) := by
  unfold firstPick
  cases hf : l.find? pr with
  | none => trivial
  | some r => exact h r (find?_mem l pr r hf)

/-! ## The table lookups against the spec -/

theorem explicit_spec (c : server.config.Config) (hc : CfgOk c) (prm : server.Params) (code : U8) :
    ∃ pk, server.select.explicit_pick c code = ok pk ∧ PickOk c pk ∧
      (pickBytes c prm pk).map octs = (specCfg c).explicit (oct code) := by
  unfold server.select.explicit_pick
  rw [explicit_loop_spec c.explicit code _ 0#usize rfl (by simp)]
  simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero]
  refine ⟨_, rfl, pickOk_firstPick c _ _ _ (fun r hr => (hc.explicit r hr).inside), ?_⟩
  rw [pickBytes_firstPick, Option.map_map]
  simp only [specCfg]
  rw [find?_congr _ (fun (r : server.config.Param) => oct r.code == oct code)
    (fun r => r.code == code) (fun r _ => oct_beq r.code code)]
  rfl

theorem subnet_spec {c p k r j prm m net binding} (h : Sel c p k r j prm m net binding) (code : U8) :
    ∃ pk, server.select.subnet_pick c p code = ok pk ∧ PickOk c pk ∧
      (pickBytes c prm pk).map octs = (specCfg c).perSubnet ((specCfg c).subnetOf net) (oct code) := by
  unfold server.select.subnet_pick
  rw [subnet_loop_spec c.pools c.subnets p code h.pool _ 0#usize rfl (by simp)]
  simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero]
  have hrow : (pickBytes c prm (firstPick c.subnets.val (fun r => r.pool == p && r.code == code)
      (·.value))).map octs =
      (c.subnets.val.find? (fun r => networkOf c.pools.val r.pool ==
          some (ip (c.pools.val[p.val]'h.pool).network) && oct r.code == oct code)).map
        (fun r => spanOf c.values.val r.value) := by
    rw [pickBytes_firstPick, Option.map_map]
    rw [find?_congr _ (fun (r : server.config.SubnetParam) =>
        networkOf c.pools.val r.pool == some (ip (c.pools.val[p.val]'h.pool).network) &&
          oct r.code == oct code)
      (fun r => r.pool == p && r.code == code) (fun r _ => by
      rw [networkOf_eq c h.cfg p h.pool, oct_beq])]
    rfl
  have hps : (specCfg c).perSubnet ((specCfg c).subnetOf net) (oct code) =
      (((c.subnets.val.find? (fun r => networkOf c.pools.val r.pool ==
          some (ip (c.pools.val[p.val]'h.pool).network) && oct r.code == oct code)).map
        (fun r => spanOf c.values.val r.value)) <|>
      poolTimerOf c.pools.val (ip (c.pools.val[p.val]'h.pool).network) (oct code)) := by
    rw [h.net]
    rfl
  have htimer : poolTimerOf c.pools.val (ip (c.pools.val[p.val]'h.pool).network) (oct code) =
      (if oct code = 58 then (c.pools.val[p.val]'h.pool).renewal_time.map durBytes
       else if oct code = 59 then (c.pools.val[p.val]'h.pool).rebinding_time.map durBytes
       else none) := by
    unfold poolTimerOf
    rw [find_network c h.cfg p h.pool]
  obtain ⟨tk, htk, hshape, hbytes⟩ := pool_timer_spec c prm (c.pools.val[p.val]'h.pool) code
  have hok := pickOk_firstPick c c.subnets.val (fun r => r.pool == p && r.code == code)
    (·.value) (fun r hr => (h.cfg.subnets r hr).2.inside)
  rw [hps, htimer, ← hrow]
  unfold firstPick at hok ⊢
  cases hfd : c.subnets.val.find? (fun r => r.pool == p && r.code == code) with
  | none =>
    refine ⟨tk, by simp only [orElse]; exact htk, ?_, ?_⟩
    · rcases hshape with rfl | ⟨b, rfl⟩
      · trivial
      · show (4#usize : Usize).val ≤ 4
        rfl
    · rw [hbytes]
      simp [pickBytes]
  | some row =>
    rw [hfd] at hok
    refine ⟨_, rfl, hok, ?_⟩
    simp [pickBytes]

theorem client_spec {c p k r j prm m net binding} (h : Sel c p k r j prm m net binding) (code : U8) :
    ∃ pk, server.select.client_pick c p k code = ok pk ∧ PickOk c pk ∧
      (pickBytes c prm pk).map octs =
        (specCfg c).perClient (.scoped ((specCfg c).subnetOf net) m.key) (oct code) := by
  unfold server.select.client_pick
  rw [client_loop_spec c.values c.clients p k code h.keyLen
    (fun r hr => (h.cfg.clients r hr).2.1) _ 0#usize rfl (by simp)]
  simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero]
  refine ⟨_, rfl, pickOk_firstPick c _ _ _ (fun r hr => (h.cfg.clients r hr).2.2.inside), ?_⟩
  rw [pickBytes_firstPick, Option.map_map, h.net]
  simp only [specCfg]
  rw [find?_congr _ (fun (r : server.config.ClientParam) =>
      networkOf c.pools.val r.pool == some (ip (c.pools.val[p.val]'h.pool).network) &&
        keySpanOf c.values.val r.key == m.key && oct r.code == oct code)
    (fun r => (r.pool == p && r.code == code) &&
      (keySpanOf c.values.val r.key == keyOf k)) (fun r _ => by
    rw [networkOf_eq c h.cfg p h.pool, oct_beq, h.key]
    cases (r.pool == p) <;> cases (r.code == code) <;> simp)]
  rfl

theorem class_spec {c p k r j prm m net binding} (h : Sel c p k r j prm m net binding) (code : U8) :
    ∃ pk, server.select.class_pick c r j code = ok pk ∧ PickOk c pk ∧
      (pickBytes c prm pk).map octs = (m.opts 60).bind (fun cls =>
        if (specCfg c).understandsClass cls then (specCfg c).perClass cls (oct code) else none) := by
  unfold server.select.class_pick
  rw [h.req.vendorClass]
  unfold octetsOf
  cases hpr : r.class.present
  · exact ⟨_, rfl, trivial, rfl⟩
  simp only [↓reduceIte, Option.bind_some]
  obtain ⟨cv, hcv, hcvv⟩ := DhcpServerDraft.value_spec r.class j h.req.classIn
  rw [hcv, bind_ok]
  rw [class_loop_spec c.values c.classes code cv
    (fun x hx => (h.cfg.classes x hx).1) _ 0#usize rfl (by simp), hcvv]
  simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero]
  refine ⟨_, rfl, pickOk_firstPick c _ _ _ (fun x hx => (h.cfg.classes x hx).2.inside), ?_⟩
  rw [pickBytes_firstPick, Option.map_map]
  have hcongr : c.classes.val.find?
      (fun x => x.code == code && decide (spanList c.values.val x.class =
        DhcpServerStep.valueOf j.val r.class)) =
      c.classes.val.find? (fun x => spanOf c.values.val x.class ==
        octs (DhcpServerStep.valueOf j.val r.class) && oct x.code == oct code) := by
    apply find?_congr
    intro x _
    rw [oct_beq, Bool.and_comm]
    congr 1
    rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq]
    exact ⟨fun h => h ▸ rfl, fun h => octs_inj h⟩
  rw [hcongr]
  by_cases hu : (specCfg c).understandsClass (octs (DhcpServerStep.valueOf j.val r.class)) = true
  · rw [ite_t _ _ hu]; rfl
  · rw [ite_f _ _ hu]
    have hn : c.classes.val.find? (fun x => spanOf c.values.val x.class ==
        octs (DhcpServerStep.valueOf j.val r.class) && oct x.code == oct code) = none := by
      rw [List.find?_eq_none]
      intro x hx hxp
      apply hu
      simp only [specCfg, List.any_eq_true]
      simp only [Bool.and_eq_true] at hxp
      exact ⟨x, hx, hxp.1⟩
    rw [hn]; rfl

theorem cast16_val (x : U16) : (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have h1 : x.val < 65536 := by have := x.hBounds; simpa using this
  have h2 := DhcpEngineValues.usize_big32
  simp only [UScalarTy.numBits]
  omega

theorem cast8_val (x : U8) : (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have h1 : x.val < 256 := by have := x.hBounds; simpa using this
  have h2 := DhcpEngineValues.usize_big32
  simp only [UScalarTy.numBits]
  omega

/-- `stored_pick`: the binding's parameter (`binding.params`). -/
theorem stored_spec {c p k r j prm m net binding} (h : Sel c p k r j prm m net binding) (code : U8) :
    ∃ pk, server.select.stored_pick prm code = ok pk ∧ PickOk c pk ∧
      (pickBytes c prm pk).map octs = binding.bind (fun b => b.params (oct code)) := by
  unfold server.select.stored_pick server.table.param_of
  rw [param_of_loop_spec prm code h.count _ 0#usize rfl (by simp), h.bind]
  simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero]
  have hcongr : (prm.entries.val.take prm.count.val).find? (fun e => oct e.code == oct code) =
      (prm.entries.val.take prm.count.val).find? (fun e => e.code == code) :=
    find?_congr _ _ _ (fun e _ => oct_beq e.code code)
  unfold paramsOf
  rw [hcongr]
  cases hf : (prm.entries.val.take prm.count.val).find? (fun e => e.code == code) with
  | none =>
    simp only [Option.map_none, bind_ok]
    exact ⟨_, rfl, trivial, rfl⟩
  | some e =>
    have hb := h.stored e (find?_mem _ _ e hf)
    simp only [Option.map_some, bind_ok]
    refine ⟨_, rfl, ?_, ?_⟩
    · show (UScalar.cast .Usize e.start).val + (UScalar.cast .Usize e.length).val ≤ 308
      rw [cast16_val, cast8_val]; exact hb
    · simp only [Option.map_some, pickBytes, cast16_val, cast8_val]

/-- `pick_is`: the pick holds the octets `v`. -/
theorem pick_is_spec (ctx : server.select.Context) (pk : server.select.Pick)
    (hok : PickOk ctx.config pk) (v : Slice U8) :
    server.select.pick_is ctx pk v =
      ok (decide (pickBytes ctx.config ctx.binding pk = some v.val)) := by
  unfold server.select.pick_is
  cases pk with
  | Nothing => simp [pickBytes]
  | Configured sp =>
    obtain ⟨s, hs, hsv⟩ := octets_spec ctx.config.values sp hok
    simp [hs, same_octets_spec, hsv, pickBytes]
  | Stored st ln =>
    have hok' : st.val + ln.val ≤ 308 := hok
    dsimp only
    obtain ⟨i, hi, hiv⟩ := Library.ok_of_spec (Usize.add_spec (x := st) (y := ln) (by
      have := DhcpEncode.usize_max_ge_2_32; omega))
    rw [hi, bind_ok]
    obtain ⟨s, hs, hsv⟩ := Library.ok_of_spec
      (Array.index_SliceIndexRangeUsizeSlice.step ctx.binding.octets { start := st, «end» := i }
        (by change st.val ≤ i.val; omega) (by change i.val ≤ (308#usize).val; simp; omega))
    rw [hs, bind_ok, same_octets_spec, hsv.1]
    simp only [pickBytes, List.slice, Option.some.injEq]
    congr 2
    rw [hiv]; congr 1; simp
  | Inline ln b =>
    have hok' : ln.val ≤ 4 := hok
    dsimp only
    simp only [Array.index_SliceIndexRangeToUsizeSlice]
    obtain ⟨s, hs, hsv⟩ := Library.ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := ln } b.to_slice
        (by change ln.val ≤ b.to_slice.val.length; simp; omega))
    rw [hs, bind_ok, same_octets_spec, hsv.1]
    simp [pickBytes, List.slice, Array.to_slice]

/-- `differs` in the spec: a value, unless it is the Host Requirements
default. -/
def differsOf (hr v : Option Dhcp.Bytes) : Option Dhcp.Bytes :=
  match v with
  | some x => if hr = some x then none else some x
  | none => none

theorem pickBytes_none (c : server.config.Config) (prm : server.Params) (pk : server.select.Pick)
    (h : pickBytes c prm pk = none) : pk = .Nothing := by
  cases pk <;> simp_all [pickBytes]

/-- `differs`: the pick, unless it holds the Host Requirements default. -/
theorem differs_spec {c p k r j prm m net binding} (h : Sel c p k r j prm m net binding)
    (pk : server.select.Pick) (hok : PickOk c pk) (code : U8) :
    ∃ pk', server.select.differs ⟨c, p, k, r, j, prm⟩ pk code = ok pk' ∧ PickOk c pk' ∧
      (pickBytes c prm pk').map octs =
        differsOf ((specCfg c).hostReq net (oct code)) ((pickBytes c prm pk).map octs) := by
  unfold server.select.differs
  obtain ⟨dp, hdp, hshape, hdb⟩ := default_pick_spec c h.cfg p h.pool net h.net code
  simp only [hdp, bind_ok]
  rw [← hdb prm]
  cases dp with
  | Nothing =>
    simp only [server.select.is_default, bind_ok, Bool.false_eq_true, ↓reduceIte]
    refine ⟨pk, rfl, hok, ?_⟩
    cases hv : pickBytes c prm pk <;> simp [differsOf, pickBytes]
  | Inline ln b =>
    have hln : ln.val ≤ 4 := hshape
    simp only [server.select.is_default, Array.index_SliceIndexRangeToUsizeSlice]
    obtain ⟨s, hs, hsv⟩ := Library.ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := ln } b.to_slice
        (by change ln.val ≤ b.to_slice.val.length; simp; omega))
    have hst : s.val = b.val.take ln.val := by rw [hsv.1]; simp [List.slice, Array.to_slice]
    rw [hs, bind_ok, pick_is_spec ⟨c, p, k, r, j, prm⟩ pk hok s, bind_ok, hst]
    by_cases he : pickBytes c prm pk = some (b.val.take ln.val)
    · simp only [he, decide_true, ↓reduceIte]
      refine ⟨_, rfl, trivial, ?_⟩
      simp [differsOf, pickBytes]
    · simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine ⟨pk, rfl, hok, ?_⟩
      cases hv : pickBytes c prm pk with
      | none => simp [differsOf]
      | some x =>
        simp only [differsOf, pickBytes, Option.map_some, Option.some.injEq]
        have : ¬ (octs (b.val.take ln.val) = octs x) := by
          intro hx; apply he; rw [hv, octs_inj hx]
        simp [this]
  | Configured _ => exact absurd hshape id
  | Stored _ _ => exact absurd hshape id

/-- `or`: the first pick that holds a value. -/
def orPick (a b : server.select.Pick) : server.select.Pick :=
  match a with
  | .Nothing => b
  | _ => a

theorem or_spec (a b : server.select.Pick) : server.select.or a b = ok (orPick a b) := by
  cases a <;> rfl

theorem orPick_ok (c : server.config.Config) (a b : server.select.Pick) (ha : PickOk c a)
    (hb : PickOk c b) : PickOk c (orPick a b) := by
  cases a <;> simp_all [orPick]

theorem orPick_bytes (c : server.config.Config) (prm : server.Params) (a b : server.select.Pick) :
    (pickBytes c prm (orPick a b)).map octs =
      ((pickBytes c prm a).map octs <|> (pickBytes c prm b).map octs) := by
  cases a <;> rfl

/-- `requested_pick`: `configured <|> hostReq`. -/
theorem requested_spec {c p k r j prm m net binding} (h : Sel c p k r j prm m net binding) (code : U8) :
    ∃ pk, server.select.requested_pick ⟨c, p, k, r, j, prm⟩ code = ok pk ∧ PickOk c pk ∧
      (pickBytes c prm pk).map octs =
        ((specCfg c).configured binding net m (oct code) <|> (specCfg c).hostReq net (oct code)) := by
  unfold server.select.requested_pick
  obtain ⟨a1, h1, o1, b1⟩ := client_spec h code
  obtain ⟨a2, h2, o2, b2⟩ := class_spec h code
  obtain ⟨a3, h3, o3, b3⟩ := subnet_spec h code
  obtain ⟨a4, h4, o4, b4⟩ := stored_spec h code
  obtain ⟨a5, h5, o5, b5⟩ := explicit_spec c h.cfg prm code
  obtain ⟨a6, h6, s6, b6⟩ := default_pick_spec c h.cfg p h.pool net h.net code
  have o6 : PickOk c a6 := by
    cases a6 <;> simp_all [DefaultShape, PickOk]
  simp only [h1, h2, h3, h4, h5, h6, or_spec, bind_ok]
  refine ⟨_, rfl, orPick_ok c _ _ o1 (orPick_ok c _ _ o2 (orPick_ok c _ _ o3
    (orPick_ok c _ _ o4 (orPick_ok c _ _ o5 o6)))), ?_⟩
  simp only [orPick_bytes, b1, b2, b3, b4, b5, b6 prm]
  simp only [Dhcp.ServerConfig.configured, orElse_assoc]

/-- `later_pick`: `later`. -/
theorem later_spec {c p k r j prm m net binding} (h : Sel c p k r j prm m net binding) (code : U8) :
    ∃ pk, server.select.later_pick ⟨c, p, k, r, j, prm⟩ code = ok pk ∧ PickOk c pk ∧
      (pickBytes c prm pk).map octs = (specCfg c).later binding net m (oct code) := by
  unfold server.select.later_pick
  obtain ⟨a4, h4, o4, b4⟩ := stored_spec h code
  obtain ⟨d4, hd4, od4, bd4⟩ := differs_spec h a4 o4 code
  obtain ⟨a1, h1, o1, b1⟩ := client_spec h code
  obtain ⟨a2, h2, o2, b2⟩ := class_spec h code
  obtain ⟨a3, h3, o3, b3⟩ := subnet_spec h code
  obtain ⟨d3, hd3, od3, bd3⟩ := differs_spec h a3 o3 code
  simp only [h4, hd4, h1, h2, h3, hd3, or_spec, bind_ok]
  refine ⟨_, rfl, orPick_ok c _ _ od4 (orPick_ok c _ _ o1 (orPick_ok c _ _ o2 od3)), ?_⟩
  simp only [orPick_bytes, bd4, b4, b1, b2, bd3, b3]
  simp only [Dhcp.ServerConfig.later, differsOf]
  rfl

/-- `choice`: the value the spec's rules choose (`wantOf`). -/
theorem choice_spec {c p k r j prm m net binding} (h : Sel c p k r j prm m net binding) (code : U8) :
    ∃ pk, server.select.choice ⟨c, p, k, r, j, prm⟩ code = ok pk ∧ PickOk c pk ∧
      (pickBytes c prm pk).map octs = wantOf c binding net m (oct code) := by
  unfold server.select.choice wantOf
  rw [h.requests code, bind_ok]
  cases m.requests (oct code)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact later_spec h code
  · simp only [↓reduceIte]
    exact requested_spec h code

end DhcpServerChoice
