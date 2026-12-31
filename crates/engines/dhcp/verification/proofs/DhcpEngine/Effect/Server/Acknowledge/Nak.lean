import DhcpEngine.Lemmas.Server.Lib
import DhcpEngine.Lemmas.Server.Select.Items

/-! # `acknowledge::State::nak`, the one place proofs read it

`nak request pool out`: a DHCPNAK (RFC 2131 Table 3). A new draft
(`Draft::new`) takes the controls (`reply::controls`, the pool's server
address) and the closing options (`reply::closing`); the message is
encoded (`reply::fixed`, `reply::encode`) and sent where
`reply::destination` says; silent when an option does not fit or the
message cannot be encoded.

Form: branching (four outcomes). `NakRun` has one constructor per outcome
and `nak_effect` is the iff. -/

set_option linter.unusedSimpArgs false

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerAck

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

/-- A run of `nak`, one constructor per outcome. -/
inductive NakRun (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (r : server.request.Request) (pool : Usize) (out : Slice U8) :
    server.Outcome × Slice U8 → Prop
  /-- The controls do not fit: silent. -/
  | uncontrolled {p : server.config.PoolRow} {d d1 : server.select.Draft}
      (pool_ : Slice.index_usize config.pools pool = ok p)
      (draft : server.select.Draft.new = ok d)
      (controls : server.reply.controls d .Nak p.server_address = ok (false, d1)) :
      NakRun inst s config r pool out (.Silent, out)
  /-- The closing options do not fit: silent. -/
  | unclosed {p : server.config.PoolRow} {d d1 d2 : server.select.Draft} {j : Slice U8}
      (pool_ : Slice.index_usize config.pools pool = ok p)
      (draft : server.select.Draft.new = ok d)
      (controls : server.reply.controls d .Nak p.server_address = ok (true, d1))
      (joined : inst.coreconvertAsRefSelf_JoinedSliceU8Inst.as_ref s.joined = ok j)
      (closing : server.reply.closing d1 r j .Nak = ok (false, d2)) :
      NakRun inst s config r pool out (.Silent, out)
  /-- The message is not encoded: silent, with what `encode` left in the
  buffer. -/
  | unencoded {p : server.config.PoolRow} {d d1 d2 d3 : server.select.Draft} {j : Slice U8}
      {fx : fictionet_proto_dhcp.dhcp.Fixed} {out1 : Slice U8}
      (pool_ : Slice.index_usize config.pools pool = ok p)
      (draft : server.select.Draft.new = ok d)
      (controls : server.reply.controls d .Nak p.server_address = ok (true, d1))
      (joined : inst.coreconvertAsRefSelf_JoinedSliceU8Inst.as_ref s.joined = ok j)
      (closing : server.reply.closing d1 r j .Nak = ok (true, d2))
      (fixed : server.reply.fixed config r .Nak 0#u32 = ok fx)
      (encode : server.reply.encode config r j .Nak fx d2 out = ok (none, d3, out1)) :
      NakRun inst s config r pool out (.Silent, out1)
  /-- The DHCPNAK, encoded into `len` octets, to `dest`. -/
  | sent {p : server.config.PoolRow} {d d1 d2 d3 : server.select.Draft} {j : Slice U8}
      {fx : fictionet_proto_dhcp.dhcp.Fixed} {out1 : Slice U8} {len : Usize} {dest : server.Dest}
      (pool_ : Slice.index_usize config.pools pool = ok p)
      (draft : server.select.Draft.new = ok d)
      (controls : server.reply.controls d .Nak p.server_address = ok (true, d1))
      (joined : inst.coreconvertAsRefSelf_JoinedSliceU8Inst.as_ref s.joined = ok j)
      (closing : server.reply.closing d1 r j .Nak = ok (true, d2))
      (fixed : server.reply.fixed config r .Nak 0#u32 = ok fx)
      (encode : server.reply.encode config r j .Nak fx d2 out = ok (some len, d3, out1))
      (destination : server.reply.destination config r .Nak 0#u32 p.server_address =
        ok dest) :
      NakRun inst s config r pool out (.Reply len dest, out1)

/-- The effect lemma of `acknowledge::State::nak`. -/
theorem nak_effect (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (r : server.request.Request) (pool : Usize) (out : Slice U8)
    (res : server.Outcome × Slice U8) :
    server.acknowledge.State.nak inst s config r pool out = ok res ↔ NakRun inst s config r pool out
        res := by
  unfold server.acknowledge.State.nak
  constructor
  · intro h
    obtain ⟨p, hp, h⟩ := bind_ok_iff.1 h
    obtain ⟨d, hd, h⟩ := bind_ok_iff.1 h
    obtain ⟨⟨c, d1⟩, hc, h⟩ := bind_ok_iff.1 h
    cases c
    · simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h
      cases ok_inj h; exact .uncontrolled hp hd hc
    simp only [uncurry_apply_pair, ↓reduceIte] at h
    obtain ⟨j, hj, h⟩ := bind_ok_iff.1 h
    obtain ⟨⟨c2, d2⟩, hcl, h⟩ := bind_ok_iff.1 h
    cases c2
    · simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h
      cases ok_inj h; exact .unclosed hp hd hc hj hcl
    simp only [uncurry_apply_pair, ↓reduceIte] at h
    obtain ⟨fx, hfx, h⟩ := bind_ok_iff.1 h
    obtain ⟨⟨o, d3, out1⟩, he, h⟩ := bind_ok_iff.1 h
    cases o with
    | none => cases ok_inj h; exact .unencoded hp hd hc hj hcl hfx he
    | some len =>
      simp only [uncurry_apply_pair] at h
      obtain ⟨dst, hdst, h⟩ := bind_ok_iff.1 h
      cases ok_inj h; exact .sent hp hd hc hj hcl hfx he hdst
  · intro hr
    cases hr with
    | uncontrolled hp hd hc =>
      rw [hp, bind_ok, hd, bind_ok, hc, DhcpServerDraft.bind_ok₂]
      simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    | unclosed hp hd hc hj hcl =>
      rw [hp, bind_ok, hd, bind_ok, hc, DhcpServerDraft.bind_ok₂]
      simp only [uncurry_apply_pair, ↓reduceIte]
      rw [hj, bind_ok, hcl, DhcpServerDraft.bind_ok₂]
      simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    | unencoded hp hd hc hj hcl hfx he =>
      rw [hp, bind_ok, hd, bind_ok, hc, DhcpServerDraft.bind_ok₂]
      simp only [uncurry_apply_pair, ↓reduceIte]
      rw [hj, bind_ok, hcl, DhcpServerDraft.bind_ok₂]
      simp only [uncurry_apply_pair, ↓reduceIte]
      simp only [uncurry_apply_pair, hfx, bind_ok, he]
    | sent hp hd hc hj hcl hfx he hdst =>
      rw [hp, bind_ok, hd, bind_ok, hc, DhcpServerDraft.bind_ok₂]
      simp only [uncurry_apply_pair, ↓reduceIte]
      rw [hj, bind_ok, hcl, DhcpServerDraft.bind_ok₂]
      simp only [uncurry_apply_pair, ↓reduceIte]
      simp only [uncurry_apply_pair, hfx, bind_ok, he]
      simp only [uncurry_apply_pair, hdst, bind_ok]

end DhcpServerAck
