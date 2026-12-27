import DhcpEngine.Inv.Server
import DhcpEngine.Lemmas.Server.Sound
import DhcpEngine.Lemmas.Server.Picks
import DhcpEngine.Effect.Server.Config.ClassesVendor
import DhcpEngine.Effect.Server.Config.ClientsVendor
import DhcpEngine.Effect.Server.Config.ExplicitVendor
import DhcpEngine.Effect.Server.Config.SubnetsVendor
import DhcpEngine.Effect.Server.Config.VendorSound
import DhcpEngine.Effect.Server.Config.VendorValueSound
import DhcpEngine.Effect.Server.Table.StoredSound
import DhcpEngine.Effect.Server.Table.ParamsVendor

/-! # The vendor rules of RFC 2132 sections 8.4 and 9.13

What `config::vendor_sound` and `table::stored_sound`
(`crates/engines/dhcp/src/server/config.rs`, `table.rs`) establish, and why every
reply then meets the vendor SHOULDs:

* `class_defined`: a class row of a sound configuration is in a code RFC
  2132 defines (`Dhcp.kindOf`), so no class value goes out in a code RFC
  2132 gives no meaning (RFC 2132 §9.13, `Dhcp.VendorReplyShould`).
* `cfg_enc`: with several items in option 43 (`VendorItems.Several`), every
  option 43 value a rule of the configuration gives is encapsulated
  vendor-specific options (RFC 2132 §8.4, `VendorEnc`).
* `params_vendor_ok`: a restored binding `stored_sound` passed holds an
  encapsulated option 43 value.
* `reply_enc`: the option 43 value of a reply that meets
  `Dhcp.ServerReplyOk` is a value the RFC 2131 §4.3.1 rules select, so it
  is encapsulated when the configuration's values and the client's binding
  are. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerInv DhcpServerReplyCfg DhcpServerPicks

namespace DhcpServerVendor

variable {M B O D Pl J : Type}

/-! ## The selection, in the RFC spec -/

/-- The option 43 values the rules of a configuration give are
encapsulated, and Host Requirements gives option 43 no default. -/
structure CfgEnc (cfg : Dhcp.ServerConfig) : Prop where
  explicit : ∀ v, cfg.explicit 43 = some v → VendorEnc v
  client : ∀ k v, cfg.perClient k 43 = some v → VendorEnc v
  cls : ∀ cl v, cfg.perClass cl 43 = some v → VendorEnc v
  subnet : ∀ s v, cfg.perSubnet s 43 = some v → VendorEnc v
  hostReq : ∀ net, cfg.hostReq net 43 = none

/-- A binding whose option 43 value, if any, is encapsulated. -/
def BindingEnc (binding : Option Dhcp.Binding) : Prop :=
  ∀ b v, binding = some b → b.params 43 = some v → VendorEnc v

theorem or_some {α : Type} {a b : Option α} {v : α} (h : (a <|> b) = some v) :
    a = some v ∨ b = some v := by
  cases a with
  | none => exact Or.inr h
  | some x => exact Or.inl h

/-- Every value the RFC 2131 §4.3.1 rules select for option 43 is one of
the configuration's or the binding's. -/
theorem choice_enc (cfg : Dhcp.ServerConfig) (hc : CfgEnc cfg) (binding : Option Dhcp.Binding)
    (hb : BindingEnc binding) (net : Dhcp.IPv4) (req : Dhcp.Message) (w : Option Dhcp.Bytes)
    (hw : w ∈ cfg.choices binding net req 43) (v : Dhcp.Bytes) (hv : w = some v) :
    VendorEnc v := by
  have hcl : ∀ (o : Option Dhcp.Bytes), (o.bind fun cls =>
      if cfg.understandsClass cls then cfg.perClass cls 43 else none) = some v → VendorEnc v := by
    intro o h
    cases o with
    | none => cases h
    | some cl =>
      simp only [Option.bind_some] at h
      split at h
      · exact hc.cls cl v h
      · cases h
  have hbd : (binding.bind fun b => b.params 43) = some v → VendorEnc v := by
    intro h
    cases hbb : binding with
    | none => rw [hbb] at h; cases h
    | some b => rw [hbb] at h; exact hb b v hbb h
  have hhr := hc.hostReq net
  subst hv
  unfold Dhcp.ServerConfig.choices at hw
  split at hw
  · rw [List.mem_singleton] at hw
    unfold Dhcp.ServerConfig.configured at hw
    have h := hw.symm
    clear hw
    repeat' (first
      | exact hc.client _ v h
      | exact hcl _ h
      | exact hc.subnet _ v h
      | exact hbd h
      | exact hc.explicit v h
      | (rw [hhr] at h; cases h)
      | (rcases or_some h with h | h))
  · rw [List.mem_singleton] at hw
    simp only [Dhcp.ServerConfig.later, hhr] at hw
    have h := hw.symm
    clear hw
    repeat' (first
      | exact hc.client _ v h
      | exact hcl _ h
      | (rcases or_some h with h | h)
      | (split at h
         · rename_i x hx
           simp only [reduceCtorEq, ite_false, Option.some.injEq] at h
           subst h
           first
             | exact hbd hx
             | exact hc.subnet _ _ hx
         · cases h))

/-- The option 43 value of a reply that meets `Dhcp.ServerReplyOk` is
encapsulated when the configuration's option 43 values and the client's
binding's are: a DHCPNAK carries no option 43 (Table 3), and a DHCPOFFER or
DHCPACK carries exactly the value the §4.3.1 rules select
(`Dhcp.ServerParamsMust`). -/
theorem reply_enc (self : Dhcp.IPv4 → Prop) (cfg : Dhcp.ServerConfig) (rx : Dhcp.IPv4)
    (db : Dhcp.ServerDb) (req : Dhcp.Message)
    (x : Dhcp.ServerSend × Dhcp.Message × Dhcp.Bytes × Dhcp.Dest)
    (h : Dhcp.ServerReplyOk self cfg rx db req x) (hc : CfgEnc cfg)
    (hdb : ∀ k b v, db.binding k = some b → b.params 43 = some v → VendorEnc v)
    (v : Dhcp.Bytes) (hv : x.2.1.opts 43 = some v) : VendorEnc v := by
  obtain ⟨s, m, b, d⟩ := x
  simp only at hv
  obtain ⟨⟨want, hsel, henc⟩, -⟩ := h
  obtain ⟨-, hsend, -, ⟨hpm, -⟩⟩ := henc
  have h43 : Dhcp.isConfigParam 43 = true := by decide
  have hbind : ∀ q, BindingEnc (match s with
      | .ackInform _ => none
      | _ => db.binding (cfg.key q rx)) := by
    intro q b0 v0 hb0 hv0
    split at hb0
    · cases hb0
    · exact hdb _ b0 v0 hb0 hv0
  have hsome : ∀ w, want 43 = some w →
      m.opts 43 = some w ∨ m.opts 43 = none → v = w := by
    intro w _ h
    rcases h with h | h
    · rw [hv] at h; exact Option.some.inj h
    · rw [hv] at h; cases h
  cases s with
  | nak q =>
    obtain ⟨-, -, -, ⟨-, -, -, ⟨-, -, -, ⟨-, -, -, ⟨-, -, hmust, -⟩⟩⟩⟩⟩ := hsend
    have := hmust 43
    simp [Dhcp.serverOptionRule, Dhcp.Req.mustHold, Dhcp.Message.has, hv] at this
  | offer q =>
    obtain ⟨h1, h2, -⟩ := hpm
    cases hw : want 43 with
    | none =>
      have := h1 43 h43 hw (Or.inl ⟨by decide, by decide⟩)
      simp [Dhcp.Message.has, hv] at this
    | some w =>
      rw [hsome w hw (h2 43 w h43 hw)]
      exact choice_enc cfg hc _ (hbind req) _ req _ (hsel 43) w hw
  | ackRequest q =>
    obtain ⟨h1, h2, -⟩ := hpm
    cases hw : want 43 with
    | none =>
      have := h1 43 h43 hw (Or.inl ⟨by decide, by decide⟩)
      simp [Dhcp.Message.has, hv] at this
    | some w =>
      rw [hsome w hw (h2 43 w h43 hw)]
      exact choice_enc cfg hc _ (hbind req) _ req _ (hsel 43) w hw
  | ackInform q =>
    obtain ⟨h1, h2, -⟩ := hpm
    cases hw : want 43 with
    | none =>
      have := h1 43 h43 hw (Or.inl trivial)
      simp [Dhcp.Message.has, hv] at this
    | some w =>
      rw [hsome w hw (h2 43 w h43 hw)]
      exact choice_enc cfg hc _ (hbind req) _ req _ (hsel 43) w hw

/-! ## `vendor_value_sound` -/

/-- With several items, an option 43 value `vendor_value_sound` passes is
encapsulated. -/
theorem value_enc (s : Slice U8)
    (h : server.config.vendor_value_sound .Several 43#u8 s = ok true) : VendorEnc (octs s.val) := by
  rw [DhcpServerEffect.vendor_value_sound_eq] at h
  split at h
  · simp only [DhcpServerEffect.vendorValueCheck] at h
    rw [DhcpRfc.encapsulated_rfc, ok.injEq, decide_eq_true_eq] at h
    exact h
  · rename_i hne
    exact absurd rfl hne

theorem oct_43 {x : U8} (h : oct x = 43) : x = 43#u8 :=
  DhcpServerReplyMsg.oct_inj (y := 43#u8) h

/-! ## The configuration's tables (`vendor_sound`) -/

/-- What `vendor_sound` checks, row by row. -/
structure VendorOk (c : server.config.Config) : Prop where
  explicit : ∀ r ∈ c.explicit.val, ∀ s, server.config.octets c.values r.value = ok s →
    server.config.vendor_value_sound c.vendor_items r.code s = ok true
  clients : ∀ r ∈ c.clients.val, ∀ s, server.config.octets c.values r.value = ok s →
    server.config.vendor_value_sound c.vendor_items r.code s = ok true
  classes : ∀ r ∈ c.classes.val, dhcp.option_defined r.code = ok true ∧
    ∀ s, server.config.octets c.values r.value = ok s →
      server.config.vendor_value_sound c.vendor_items r.code s = ok true
  subnets : ∀ r ∈ c.subnets.val, ∀ s, server.config.octets c.values r.value = ok s →
    server.config.vendor_value_sound c.vendor_items r.code s = ok true

theorem vendor_sound_ok (c : server.config.Config) (h : server.config.vendor_sound c = ok true) :
    VendorOk c := by
  have r := (DhcpServerEffect.vendor_sound_true c).1 h
  have h1 := (DhcpServerEffect.explicit_vendor_true _ _ _).1 r.explicit
  have h2 := (DhcpServerEffect.clients_vendor_true _ _ _).1 r.clients
  have h3 := (DhcpServerEffect.classes_vendor_true _ _ _).1 r.classes
  have h4 := (DhcpServerEffect.subnets_vendor_true _ _ _).1 r.subnets
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    intro s hs
    obtain ⟨s', hs', hv⟩ := h1 k hk
    rw [hs, ok.injEq] at hs'
    subst hs'
    exact hv
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    intro s hs
    obtain ⟨s', hs', hv⟩ := h2 k hk
    rw [hs, ok.injEq] at hs'
    subst hs'
    exact hv
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    refine ⟨(h3 k hk).defined, fun s hs => ?_⟩
    obtain ⟨s', hs', hv⟩ := (h3 k hk).value
    rw [hs, ok.injEq] at hs'
    subst hs'
    exact hv
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    intro s hs
    obtain ⟨s', hs', hv⟩ := h4 k hk
    rw [hs, ok.injEq] at hs'
    subst hs'
    exact hv

/-- A sound configuration passed `vendor_sound`. -/
theorem sound_vendor (c : server.config.Config) (h : server.config.sound c = ok true) :
    VendorOk c :=
  vendor_sound_ok c (cfg_of_sound c h).vendor

/-! ## The configuration, in the RFC spec -/

/-- A value of a row of a sound configuration, as the spec reads it, is the
octets `config::octets` reads. -/
theorem span_value (values : Slice U8) (sp : server.config.Span) (h : SpanIn values sp) :
    ∃ s, server.config.octets values sp = ok s ∧ spanOf values.val sp = octs s.val := by
  obtain ⟨s, hs, hsv⟩ := octets_spec values sp h
  exact ⟨s, hs, by rw [hsv]; rfl⟩

/-- A class row of a sound configuration is in a code RFC 2132 defines:
`perClass` gives a value only for such a code. -/
theorem class_defined (c : server.config.Config) (h : server.config.sound c = ok true)
    (cl : Dhcp.Bytes) (code : UInt8) (v : Dhcp.Bytes)
    (hv : (specCfg c).perClass cl code = some v) : (Dhcp.kindOf code).isSome = true := by
  simp only [specCfg, Option.map_eq_some_iff] at hv
  obtain ⟨r, hr, -⟩ := hv
  have hmem := List.mem_of_find?_eq_some hr
  have hcode := List.find?_some hr
  simp only [Bool.and_eq_true, beq_iff_eq] at hcode
  have hd := ((sound_vendor c h).classes r hmem).1
  rw [DhcpRfc.option_defined_rfc, ok.injEq] at hd
  rw [← hcode.2]
  exact hd

/-- With several items, every option 43 value of a sound configuration's
rules is encapsulated. -/
theorem cfg_enc (c : server.config.Config) (h : server.config.sound c = ok true)
    (hsev : c.vendor_items = .Several) : CfgEnc (specCfg c) := by
  have hv := sound_vendor c h
  have hok := cfg_of_sound c h
  have enc : ∀ (code : U8) (sp : server.config.Span), oct code = 43 → SpanIn c.values sp →
      (∀ s, server.config.octets c.values sp = ok s →
        server.config.vendor_value_sound c.vendor_items code s = ok true) →
      VendorEnc (spanOf c.values.val sp) := by
    intro code sp hc hin hall
    obtain ⟨s, hs, hsv⟩ := span_value c.values sp hin
    have := hall s hs
    rw [hsev, oct_43 hc] at this
    rw [hsv]
    exact value_enc s this
  refine {
    explicit := fun w hw => ?_, client := fun k w hw => ?_, cls := fun cl w hw => ?_,
    subnet := fun sn w hw => ?_, hostReq := fun net => ?_ }
  · simp only [specCfg, Option.map_eq_some_iff] at hw
    obtain ⟨r, hr, rfl⟩ := hw
    have hmem := List.mem_of_find?_eq_some hr
    have hcode := List.find?_some hr
    simp only [beq_iff_eq] at hcode
    exact enc r.code r.value hcode (hok.explicit r hmem).inside (hv.explicit r hmem)
  · simp only [specCfg] at hw
    split at hw
    · simp only [Option.map_eq_some_iff] at hw
      obtain ⟨r, hr, rfl⟩ := hw
      have hmem := List.mem_of_find?_eq_some hr
      have hcode := List.find?_some hr
      simp only [Bool.and_eq_true, beq_iff_eq] at hcode
      exact enc r.code r.value hcode.2 (hok.clients r hmem).param.inside (hv.clients r hmem)
    · cases hw
  · simp only [specCfg, Option.map_eq_some_iff] at hw
    obtain ⟨r, hr, rfl⟩ := hw
    have hmem := List.mem_of_find?_eq_some hr
    have hcode := List.find?_some hr
    simp only [Bool.and_eq_true, beq_iff_eq] at hcode
    exact enc r.code r.value hcode.2 (hok.classes r hmem).param.inside (hv.classes r hmem).2
  · simp only [specCfg, Option.map_eq_some_iff] at hw
    obtain ⟨r, hr, rfl⟩ := hw
    have hmem := List.mem_of_find?_eq_some hr
    have hcode := List.find?_some hr
    simp only [Bool.and_eq_true, beq_iff_eq] at hcode
    exact enc r.code r.value hcode.2 (hok.subnets r hmem).param.inside (hv.subnets r hmem)
  · simp [Dhcp.ServerConfig.hostReq, DhcpHostDefaults.subnetDefault,
      DhcpHostDefaults.hostRequirement]

/-! ## The bindings -/

/-- With several items, the option 43 value of every binding the database
view shows is encapsulated. -/
theorem db_enc (inst : server.Memory M B O D Pl J) (config : server.config.Config)
    (s : server.Server M B O D Pl J) (hI : Inv inst config s) (hsev : config.vendor_items = .Several) :
    ∀ k b v, (dbOf inst s).binding k = some b → b.params 43 = some v → VendorEnc v := by
  intro k b v hb hv
  simp only [dbOf, Option.map_eq_some_iff] at hb
  obtain ⟨r, hr, rfl⟩ := hb
  have hmem : r ∈ rowsOf inst s := List.mem_of_find?_eq_some hr
  exact (hI.rows r hmem).vendor hsev v hv

/-! ## Restored parameters (`stored_sound`) -/

/-- A stored parameter set `stored_sound` passed: what `params_sound`
checks, and with several items an encapsulated option 43 value. -/
theorem stored_sound_ok (items : server.config.VendorItems) (p : server.Params)
    (h : server.table.stored_sound items p = ok true) :
    server.table.params_sound p = ok true ∧
      (items = .Several → (p.count.val ≤ 154 ∧
        ∀ e ∈ p.entries.val.take p.count.val, e.start.val + e.length.val ≤ 308) →
        ∀ v, paramsOf p 43 = some v → VendorEnc v) := by
  obtain ⟨hb, hpv⟩ := (DhcpServerEffect.stored_sound_true items p).1 h
  refine ⟨hb, fun hsev _ v hv => ?_⟩
  subst hsev
  obtain ⟨_, hrow⟩ := (DhcpServerEffect.params_vendor_true .Several p).1 hpv
  simp only [paramsOf, Option.map_eq_some_iff] at hv
  obtain ⟨e, he, rfl⟩ := hv
  obtain ⟨k, hk, hke⟩ := List.mem_iff_getElem.1 (List.mem_of_find?_eq_some he)
  have hcode := List.find?_some he
  simp only [beq_iff_eq] at hcode
  simp only [List.length_take] at hk
  have hk' : k < p.count.val := by omega
  have hget : p.entries.val[k]'(by rw [DhcpServerEffect.stored_entries_len]; omega) = e := by
    rw [← hke]; simp
  obtain ⟨-, s, hsv, hvs⟩ := hrow k hk'
  rw [hget, oct_43 hcode] at hvs
  rw [hget] at hsv
  have := value_enc s hvs
  rw [hsv] at this
  exact this

end DhcpServerVendor
