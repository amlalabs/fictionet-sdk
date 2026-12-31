import DhcpEngine.Lemmas.Server.HostReq
import DhcpEngine.Effect.Server.Table.ParamOf
import DhcpEngine.Effect.Server.Select.ExplicitPick
import DhcpEngine.Effect.Server.Select.SubnetPick
import DhcpEngine.Effect.Server.Select.ClientPick
import DhcpEngine.Effect.Server.Select.ClassPick
import DhcpEngine.Effect.Server.Select.StoredPick
import DhcpEngine.Effect.Server.Select.PickIs
import DhcpEngine.Effect.Server.Select.IsDefault
import DhcpEngine.Effect.Server.Select.Differs
import DhcpEngine.Effect.Server.Select.RequestedPick
import DhcpEngine.Effect.Server.Select.LaterPick
import DhcpEngine.Effect.Server.Select.Choice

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

/-- `Sel` of the fields of a selection context. -/
abbrev CtxSel (ctx : server.select.Context) (m : Dhcp.Message) (net : Dhcp.IPv4)
    (binding : Option Dhcp.Binding) : Prop :=
  Sel ctx.config ctx.pool ctx.key ctx.request ctx.joined ctx.binding m net binding

/-- The fields of a selection context the code built. -/
structure CtxIs (ctx : server.select.Context) (c : server.config.Config) (p : Usize)
    (k : server.Key) (r : server.request.Request) (j : Slice U8) (prm : server.Params) :
    Prop where
  config : ctx.config = c
  pool : ctx.pool = p
  key : ctx.key = k
  request : ctx.request = r
  joined : ctx.joined = j
  binding : ctx.binding = prm

theorem CtxIs.self (ctx : server.select.Context) :
    CtxIs ctx ctx.config ctx.pool ctx.key ctx.request ctx.joined ctx.binding where
  config := rfl
  pool := rfl
  key := rfl
  request := rfl
  joined := rfl
  binding := rfl

/-- A selection over a context's fields is one over the context. -/
theorem CtxIs.sel {ctx c p k r j prm m net binding} (hx : CtxIs ctx c p k r j prm)
    (h : Sel c p k r j prm m net binding) : CtxSel ctx m net binding := by
  cases hx
  subst_vars
  exact h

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
    pickBytes c prm (firstPick l pr v) = (l.find? pr).map (fun r => spanList c.values.val (v r)) :=
        by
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
  rw [DhcpServerSelect.explicit_pick_eq]
  refine ⟨_, rfl, pickOk_firstPick c _ _ _ (fun r hr => (hc.explicit r hr).inside), ?_⟩
  rw [pickBytes_firstPick, Option.map_map]
  simp only [specCfg]
  rw [find?_congr _ (fun (r : server.config.ParamRow) => oct r.code == oct code)
    (fun r => r.code == code) (fun r _ => oct_beq r.code code)]
  rfl

theorem subnet_spec {c p k r j prm m net binding} (h : Sel c p k r j prm m net binding) (code : U8)
    :
    ∃ pk, server.select.subnet_pick c p code = ok pk ∧ PickOk c pk ∧
      (pickBytes c prm pk).map octs = (specCfg c).perSubnet ((specCfg c).subnetOf net) (oct code) :=
          by
  obtain ⟨a, ha, hav⟩ := address_octets_spec (c.pools.val[p.val]'h.pool).mask
  rw [DhcpServerSelect.subnet_pick_eq c p code h.pool a ha]
  refine ⟨_, rfl, orPick_ok c _ _
    (pickOk_firstPick c _ _ _ (fun r hr => (h.cfg.subnets r hr).param.inside))
    (by split <;> simp [PickOk]), ?_⟩
  rw [orPick_bytes, pickBytes_firstPick, Option.map_map, h.net]
  simp only [specCfg]
  rw [find?_congr _ (fun (r : server.config.SubnetParamRow) =>
      networkOf c.pools.val r.pool == some (ip (c.pools.val[p.val]'h.pool).network) &&
        oct r.code == oct code)
    (fun r => r.pool == p && r.code == code) (fun r _ => by
    rw [networkOf_eq c h.cfg p h.pool, oct_beq]), pool_find c h.cfg p h.pool, Option.map_some,
    ← hav, show (1 : UInt8) = oct 1#u8 from rfl, oct_beq]
  congr 1
  by_cases h1 : code = 1#u8 <;>
    simp [h1, pickBytes, List.take_of_length_le (show a.val.length ≤ 4 by simp)]

theorem client_spec {c p k r j prm m net binding} (h : Sel c p k r j prm m net binding) (code : U8)
    :
    ∃ pk, server.select.client_pick c p k code = ok pk ∧ PickOk c pk ∧
      (pickBytes c prm pk).map octs =
        (specCfg c).perClient (.scoped ((specCfg c).subnetOf net) m.key) (oct code) := by
  rw [DhcpServerSelect.client_pick_eq c p k code h.keyLen (fun r hr => (h.cfg.clients r hr).key)]
  refine ⟨_, rfl, pickOk_firstPick c _ _ _ (fun r hr => (h.cfg.clients r hr).param.inside), ?_⟩
  rw [pickBytes_firstPick, Option.map_map, h.net]
  simp only [specCfg]
  rw [find?_congr _ (fun (r : server.config.ClientParamRow) =>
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
        if (specCfg c).understandsClass cls then (specCfg c).perClass cls (oct code) else none) :=
            by
  rw [h.req.vendorClass]
  unfold octetsOf
  cases hpr : r.class.present
  · exact ⟨_, DhcpServerSelect.class_pick_absent c r j code hpr, trivial, rfl⟩
  simp only [↓reduceIte, Option.bind_some]
  obtain ⟨cv, hcv, hcvv⟩ := DhcpServerDraft.value_spec r.class j h.req.classIn
  rw [DhcpServerSelect.class_pick_present c r j code cv (fun x hx => (h.cfg.classes x hx).class_)
      hpr hcv,
    hcvv]
  refine ⟨_, rfl, pickOk_firstPick c _ _ _ (fun x hx => (h.cfg.classes x hx).param.inside), ?_⟩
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
  · rw [ite_eq_left hu]; rfl
  · rw [ite_eq_right hu]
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

/-- The spec's parameter of a binding: the recorded one, but for T1 and T2. -/
theorem bind_param (B : Option Dhcp.Binding) (c : UInt8) :
    B.bind (fun b => b.param c) =
      if c = 58 ∨ c = 59 then none else B.bind (fun b => b.params c) := by
  cases B <;> simp [Dhcp.Binding.param]

/-- `stored_pick`: the binding's parameter (`binding.param`). -/
theorem stored_spec {c p k r j prm m net binding} (h : Sel c p k r j prm m net binding) (code : U8)
    :
    ∃ pk, server.select.stored_pick prm code = ok pk ∧ PickOk c pk ∧
      (pickBytes c prm pk).map octs = binding.bind (fun b => b.param (oct code)) := by
  rw [DhcpServerSelect.stored_pick_eq prm code _ (DhcpServerEffect.param_of_eq prm code h.count),
    bind_param, h.bind]
  by_cases ht : code = 58#u8 ∨ code = 59#u8
  · rw [ite_eq_left ht, ite_eq_left (ht.imp (fun h => h ▸ rfl) (fun h => h ▸ rfl))]
    exact ⟨_, rfl, trivial, rfl⟩
  rw [ite_eq_right ht, ite_eq_right (fun h => ht (h.imp
    (DhcpServerEffect.oct_inj (y := 58#u8)) (DhcpServerEffect.oct_inj (y := 59#u8))))]
  simp only [DhcpServerEffect.paramOf]
  have hcongr : (prm.entries.val.take prm.count.val).find? (fun e => oct e.code == oct code) =
      (prm.entries.val.take prm.count.val).find? (fun e => e.code == code) :=
    find?_congr _ _ _ (fun e _ => oct_beq e.code code)
  unfold paramsOf
  rw [hcongr]
  cases hf : (prm.entries.val.take prm.count.val).find? (fun e => e.code == code) with
  | none =>
    simp only [Option.map_none]
    exact ⟨_, rfl, trivial, rfl⟩
  | some e =>
    have hb := h.stored e (find?_mem _ _ e hf)
    simp only [Option.map_some]
    refine ⟨_, rfl, ?_, ?_⟩
    · show (UScalar.cast .Usize e.start).val + (UScalar.cast .Usize e.length).val ≤ 308
      rw [cast16_val, cast8_val]; exact hb
    · simp [Option.elim, pickBytes]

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
theorem differs_spec {ctx m net binding} (h : CtxSel ctx m net binding)
    (pk : server.select.Pick) (hok : PickOk ctx.config pk) (code : U8) :
    ∃ pk', server.select.differs ctx pk code = ok pk' ∧ PickOk ctx.config pk' ∧
      (pickBytes ctx.config ctx.binding pk').map octs =
        differsOf ((specCfg ctx.config).hostReq net (oct code))
            ((pickBytes ctx.config ctx.binding pk).map octs) := by
  obtain ⟨dp, hdp, hshape, hdb⟩ := default_pick_spec ctx.config h.cfg ctx.pool h.pool net h.net code
  rw [← hdb ctx.binding]
  cases dp with
  | Nothing =>
    rw [DhcpServerSelect.differs_eq ctx pk code _ false hdp
      (DhcpServerSelect.is_default_other ctx pk _ (fun _ _ h => by cases h))]
    refine ⟨pk, rfl, hok, ?_⟩
    cases hv : pickBytes ctx.config ctx.binding pk <;> simp [differsOf, pickBytes]
  | Default ln b =>
    have hln : ln.val ≤ 4 := hshape
    obtain ⟨s, hst, hs⟩ := DhcpServerSelect.is_default_default ctx pk ln b hln
    rw [DhcpServerSelect.differs_eq ctx pk code _ _ hdp (hs.trans (pick_is_spec ctx pk hok s)), hst]
    by_cases he : pickBytes ctx.config ctx.binding pk = some (b.val.take ln.val)
    · simp only [he, decide_true, ↓reduceIte]
      refine ⟨_, rfl, trivial, ?_⟩
      simp [differsOf, pickBytes]
    · simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine ⟨pk, rfl, hok, ?_⟩
      cases hv : pickBytes ctx.config ctx.binding pk with
      | none => simp [differsOf]
      | some x =>
        simp only [differsOf, pickBytes, Option.map_some, Option.some.injEq]
        have : ¬ (octs (b.val.take ln.val) = octs x) := by
          intro hx; apply he; rw [hv, octs_inj hx]
        simp [this]
  | Configured _ => exact absurd hshape id
  | Stored _ _ => exact absurd hshape id

/-- `requested_pick`: `configured <|> hostReq`. -/
theorem requested_spec {ctx m net binding} (h : CtxSel ctx m net binding) (code : U8) :
    ∃ pk, server.select.requested_pick ctx code = ok pk ∧ PickOk ctx.config pk ∧
      (pickBytes ctx.config ctx.binding pk).map octs =
        ((specCfg ctx.config).configured binding net m (oct code) <|> (specCfg ctx.config).hostReq
            net (oct code)) := by
  obtain ⟨a1, h1, o1, b1⟩ := client_spec h code
  obtain ⟨a2, h2, o2, b2⟩ := class_spec h code
  obtain ⟨a3, h3, o3, b3⟩ := subnet_spec h code
  obtain ⟨a4, h4, o4, b4⟩ := stored_spec h code
  obtain ⟨a5, h5, o5, b5⟩ := explicit_spec ctx.config h.cfg ctx.binding code
  obtain ⟨a6, h6, s6, b6⟩ := default_pick_spec ctx.config h.cfg ctx.pool h.pool net h.net code
  have o6 : PickOk ctx.config a6 := by
    cases a6 <;> simp_all [DefaultShape, PickOk]
  rw [DhcpServerSelect.requested_pick_eq ctx code _ _ _ _ _ _ h1 h2 h3 h4 h5 h6]
  refine ⟨_, rfl, orPick_ok ctx.config _ _ o1
      (orPick_ok ctx.config _ _ o2 (orPick_ok ctx.config _ _ o3
    (orPick_ok ctx.config _ _ o4 (orPick_ok ctx.config _ _ o5 o6)))), ?_⟩
  simp only [orPick_bytes, b1, b2, b3, b4, b5, b6 ctx.binding]
  simp only [Dhcp.ServerConfig.configured, orElse_assoc]

/-- `later_pick`: `later`. -/
theorem later_spec {ctx m net binding} (h : CtxSel ctx m net binding) (code : U8) :
    ∃ pk, server.select.later_pick ctx code = ok pk ∧ PickOk ctx.config pk ∧
      (pickBytes ctx.config ctx.binding pk).map octs = (specCfg ctx.config).later binding net m
          (oct code) := by
  obtain ⟨a4, h4, o4, b4⟩ := stored_spec h code
  obtain ⟨d4, hd4, od4, bd4⟩ := differs_spec h a4 o4 code
  obtain ⟨a1, h1, o1, b1⟩ := client_spec h code
  obtain ⟨a2, h2, o2, b2⟩ := class_spec h code
  obtain ⟨a3, h3, o3, b3⟩ := subnet_spec h code
  obtain ⟨d3, hd3, od3, bd3⟩ := differs_spec h a3 o3 code
  rw [DhcpServerSelect.later_pick_eq ctx code _ _ _ _ _ _ h4 hd4 h1 h2 h3 hd3]
  refine ⟨_, rfl, orPick_ok ctx.config _ _ od4
      (orPick_ok ctx.config _ _ o1 (orPick_ok ctx.config _ _ o2 od3)), ?_⟩
  simp only [orPick_bytes, bd4, b4, b1, b2, bd3, b3]
  simp only [Dhcp.ServerConfig.later, differsOf]
  rfl

/-- `choice`: the value the spec's rules choose (`wantOf`). -/
theorem choice_spec {ctx m net binding} (h : CtxSel ctx m net binding) (code : U8) :
    ∃ pk, server.select.choice ctx code = ok pk ∧ PickOk ctx.config pk ∧
      (pickBytes ctx.config ctx.binding pk).map octs = wantOf ctx.config binding net m (oct code) :=
          by
  rw [DhcpServerSelect.choice_eq ctx code _ (h.requests code)]
  unfold wantOf
  cases m.requests (oct code)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact later_spec h code
  · simp only [↓reduceIte]
    exact requested_spec h code

end DhcpServerChoice
