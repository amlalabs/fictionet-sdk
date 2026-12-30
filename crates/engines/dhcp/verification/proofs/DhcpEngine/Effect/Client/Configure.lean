import FictionetEngineDhcp.Groups.Client_mask
import DhcpEngine.Effect.BroadcastAddress
import DhcpEngine.Effect.Result
import DhcpEngine.Record.Build
import FictionetEngineDhcp.Groups.Client_configure

/-! # `Client::configure`, the one place proofs read it

Form: Run + iff (`ConfigureRun`, `configure_effect`).

`configure` builds the configuration a message gives for `address`: whether
the vendor is recognized (`Client.vendor_recognized`), the codes it covers
among the client's default parameters and the host's catalog codes
(`covered_codes`, in the scratch arena), the broadcast address
(`ConfigureBroadcast`: none when the message gives option 28 or the client
falls back to the limited broadcast, else from the mask, `Client.mask`),
and a copy of the message (`Received::clone`). `configure_effect` states a
run as `ConfigureRun`. It is the only proof that unfolds `Client.configure`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M O Q V W S : Type _}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M B O Q V W S)

/-- The broadcast address for `address` under the mask `o`. -/
def broadcastOf (address : core.net.ip_addr.Ipv4Addr) (o : Option U32) :
    Option core.net.ip_addr.Ipv4Addr :=
  o.map fun mask => DhcpAddress.addr (broadcastAddress (DhcpAddress.num address) mask)

/-- How `configure` picks the broadcast address, after option 28 was looked
for (`b`). -/
inductive ConfigureBroadcast (c : Client B M O Q V W S) (m : Received B)
    (address : core.net.ip_addr.Ipv4Addr) :
    Bool → Client B M O Q V W S × Option core.net.ip_addr.Ipv4Addr → Prop
  | given : ConfigureBroadcast c m address true (c, none)
  | fallback (fallback : c.fallback_broadcast = true) :
      ConfigureBroadcast c m address false (c, none)
  | from_mask {o : Option U32} {c₁ : Client B M O Q V W S}
      (fallback : c.fallback_broadcast = false)
      (mask : Client.mask asRef cl inst c m = ok (o, c₁)) :
      ConfigureBroadcast c m address false (c₁, broadcastOf address o)

/-- A run of `Client::configure`. -/
inductive ConfigureRun (c : Client B M O Q V W S) (m : Received B)
  (address : core.net.ip_addr.Ipv4Addr) :
    Configuration B × Client B M O Q V W S → Prop
  | run {vendor b : Bool} {c₁ c₂ c₃ : Client B M O Q V W S} {vals defs : Slice U8}
      {sc sc₁ : Slice U8} {back : Slice U8 → S} {covered : Codes}
      {bc : Option core.net.ip_addr.Ipv4Addr}
      {r : Received B}
      (recognized : Client.vendor_recognized asRef cl inst c m = ok (vendor, c₁))
      (values : inst.coreconvertAsRefSelf_ValuesSliceU8Inst.as_ref c₁.values = ok vals)
      (defaults : span_octets vals c₁.config.defaults = ok defs)
      (scratch : inst.coreconvertAsMutSelf_ScratchSliceU8Inst.as_mut c₁.scratch =
        ok (sc, back))
      (codes : covered_codes asRef defs c₁.host_rows c₁.index sc m vendor = ok (covered, sc₁))
      (param : Client.parameter asRef cl inst
        { c₁ with scratch := back sc₁ } m 28#u8 = ok (b, c₂))
      (broadcast : ConfigureBroadcast asRef cl inst c₂ m address b (c₃, bc))
      (copy : Received.Insts.CoreCloneClone.clone cl m = ok r) :
      ConfigureRun c m address
        (DhcpBuild.configuration address (some r) vendor covered bc, c₃)

/-- The effect lemma of `Client::configure`. -/
theorem configure_effect (c : Client B M O Q V W S) (m : Received B)
    (address : core.net.ip_addr.Ipv4Addr)
    (r : Configuration B × Client B M O Q V W S) :
    Client.configure asRef cl inst c m address = ok r ↔
      ConfigureRun asRef cl inst c m address r := by
  unfold Client.configure
  constructor
  · intro h
    obtain ⟨⟨vendor, c₁⟩, hv, h⟩ := bind_eq_ok.mp h
    rw [uncurry_apply_pair] at h
    obtain ⟨vals, hv', h⟩ := bind_eq_ok.mp h
    obtain ⟨defs, hd, h⟩ := bind_eq_ok.mp h
    obtain ⟨⟨sc, back⟩, hs, h⟩ := bind_eq_ok.mp h
    rw [uncurry_apply_pair] at h
    obtain ⟨⟨covered, sc₁⟩, hc, h⟩ := bind_eq_ok.mp h
    rw [uncurry_apply_pair] at h
    obtain ⟨⟨b, c₂⟩, hp, h⟩ := bind_eq_ok.mp h
    rw [uncurry_apply_pair] at h
    obtain ⟨⟨c₃, bc⟩, hb, h⟩ := bind_eq_ok.mp h
    rw [uncurry_apply_pair] at h
    obtain ⟨r, hr, h⟩ := bind_eq_ok.mp h
    rw [← ok_inj h]
    have hbr : ConfigureBroadcast asRef cl inst c₂ m address b (c₃, bc) := by
      cases b with
      | true =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hb)
        exact .given
      | false =>
        cases hf : c₂.fallback_broadcast with
        | true =>
          rw [hf] at hb
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hb)
          exact .fallback hf
        | false =>
          rw [hf] at hb
          obtain ⟨⟨o, c₄⟩, hm, hb⟩ := bind_eq_ok.mp hb
          rw [uncurry_apply_pair] at hb
          obtain ⟨o1, ho, hb⟩ := bind_eq_ok.mp hb
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hb)
          have e : o1 = broadcastOf address o := by
            cases o with
            | none => exact (ok_inj ho).symm
            | some k =>
              simp only [broadcast_of_eq, bind_ok] at ho
              exact (ok_inj ho).symm
          subst e
          exact .from_mask hf hm
    exact .run hv hv' hd hs hc hp hbr hr
  · intro run
    cases run with
    | @run vendor b c₁ c₂ c₃ vals defs sc sc₁ back covered bc r hv hv' hd hs hc hp hbr hr =>
      refine bind_eq_ok.mpr ⟨_, hv, bind_eq_ok.mpr ⟨_, hv', bind_eq_ok.mpr ⟨_, hd, bind_eq_ok.mpr ⟨_, hs,
        bind_eq_ok.mpr ⟨_, hc, bind_eq_ok.mpr ⟨_, hp, bind_eq_ok.mpr ⟨(c₃, bc), ?_,
          bind_eq_ok.mpr ⟨_, hr, rfl⟩⟩⟩⟩⟩⟩⟩⟩
      cases hbr with
      | given => rfl
      | fallback hf => simp only [hf, Bool.false_eq_true, ↓reduceIte]
      | @from_mask o c₄ hf hm =>
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        refine bind_eq_ok.mpr ⟨_, hm, bind_eq_ok.mpr ⟨_, ?_, rfl⟩⟩
        cases o with
        | none => rfl
        | some k => simp [broadcastOf, broadcast_of_eq]

end DhcpEffect
