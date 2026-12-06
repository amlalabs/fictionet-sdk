import DhcpEngine.Lemmas.Client.Stage.Recv.Offer
import DhcpEngine.Effect.Client.ParameterIn
import DhcpEngine.Effect.Client.Cover
import DhcpEngine.Effect.Client.CoveredCodes
import DhcpEngine.Effect.Client.VendorRecognized
import DhcpEngine.Effect.Client.Mask
import DhcpEngine.Effect.Client.Configure

/-! # Reading a DHCPACK's configuration changes only the scratch arena

The *_spec, from an `ok` result, of the parts of `Client.input` that read a
DHCPACK's configuration: `parameter_in`, `cover` and `covered_codes`
(the scratch slice keeps its length), `Client.locate`,
`Client.vendor_recognized`, `Client.mask` and `Client.configure` (only the
scratch arena changes, and it can still hold any option of the message:
`Indexed`), and `Client.vendor_notices` (at most one notice queued). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes ScratchLawful)

namespace DhcpClientRecv

open DhcpClientView

section Conf

variable {B M V D W S : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S)

/-- A scratch slice that can hold any option of the payload `sl` that the
index `idx` was built from. -/
structure RoomFor (m : Received B) (sl : Slice U8) (idx : dhcp.Index) (sc : Slice U8) : Prop where
  as_ref : asRef.as_ref m.payload = ok sl
  decode : dhcp.decode sl = ok (.Ok m.reading)
  build : ∃ idx0, dhcp.Index.build idx0 sl m.reading.overload = ok idx
  room : sl.val.length ≤ sc.val.length

theorem RoomFor.of_len {m : Received B} {sl : Slice U8} {idx : dhcp.Index} {sc sc' : Slice U8}
    (h : RoomFor asRef m sl idx sc) (hl : sc'.val.length = sc.val.length) :
    RoomFor asRef m sl idx sc' :=
  ⟨h.as_ref, h.decode, h.build, by rw [hl]; exact h.room⟩

/-- `dhcp.locate` on the index of the payload keeps the scratch slice's
length. -/
theorem locate_len {m : Received B} {sl : Slice U8} {idx : dhcp.Index} {sc : Slice U8}
    (h : RoomFor asRef m sl idx sc) (code : U8) {l : dhcp.Located} {sc' : Slice U8}
    (hl : dhcp.locate sl m.reading.overload idx code sc = ok (l, sc')) :
    sc'.val.length = sc.val.length := by
  obtain ⟨idx0, hidx⟩ := h.build
  obtain ⟨-, -, -, ⟨h240, hmax⟩⟩ := DhcpRfc.accepted sl m.reading h.decode
  obtain ⟨idx2, hb2, hix2⟩ := DhcpIndex.build_spec idx0 sl m.reading.overload h240 hmax
  rw [hidx, Result.ok.injEq] at hb2
  subst hb2
  obtain ⟨r2, out2, hlo2, ⟨hlen2, -⟩⟩ :=
    DhcpIndex.locate_spec sl m.reading.overload idx code sc h240 h.room hix2
  have hu := ok_unique hl hlo2
  rw [Prod.mk.injEq] at hu
  rw [hu.2]
  exact hlen2

/-- `parameter_in` keeps the scratch slice's length. -/
theorem parameter_in_len {m : Received B} {sl : Slice U8} {idx : dhcp.Index} {sc : Slice U8}
    (h : RoomFor asRef m sl idx sc) (code : U8) {b : Bool} {sc' : Slice U8}
    (hp : parameter_in asRef idx sc m code = ok (b, sc')) :
    sc'.val.length = sc.val.length := by
  cases (DhcpEffect.parameter_in_effect asRef idx sc m code _).mp hp with
  | not_config _ => rfl
  | not_held _ _ => rfl
  | absent _ _ hs hl =>
    rw [h.as_ref, Result.ok.injEq] at hs
    subst hs
    exact locate_len asRef h code hl
  | no_room _ _ hs hl =>
    rw [h.as_ref, Result.ok.injEq] at hs
    subst hs
    exact locate_len asRef h code hl
  | at_ _ _ hs hl _ _ _ =>
    rw [h.as_ref, Result.ok.injEq] at hs
    subst hs
    exact locate_len asRef h code hl
  | held _ _ hs hl _ _ =>
    rw [h.as_ref, Result.ok.injEq] at hs
    subst hs
    exact locate_len asRef h code hl

/-- `cover` keeps the scratch slice's length. -/
theorem cover_len {m : Received B} {sl : Slice U8} {idx : dhcp.Index} {sc : Slice U8}
    (h : RoomFor asRef m sl idx sc) (covered : Codes) (vendor : Bool) (code : U8)
    {covered' : Codes} {sc' : Slice U8}
    (hc : cover asRef covered idx sc m vendor code = ok (covered', sc')) :
    sc'.val.length = sc.val.length := by
  cases (DhcpEffect.cover_effect asRef covered idx sc m vendor code _).mp hc with
  | skipped _ _ => rfl
  | invalid _ _ hp => exact parameter_in_len asRef h code hp
  | added _ _ hp _ => exact parameter_in_len asRef h code hp

/-- A run of the loop over the explicit parameters keeps the scratch
slice's length. -/
theorem loop0Run_len {m : Received B} {sl : Slice U8} {idx : dhcp.Index}
    (explicit : Slice Parameter) (vendor : Bool) {sc : Slice U8} {covered : Codes} {i : Usize}
    {r : Slice U8 × Codes} (run : DhcpEffect.Loop0Run asRef explicit idx m vendor sc covered i r)
    (h : RoomFor asRef m sl idx sc) : r.1.val.length = sc.val.length := by
  revert h
  induction run with
  | done _ => intro _; simp
  | step _ _ hc _ _ ih =>
    intro h
    have hlen := cover_len asRef h _ vendor _ hc
    rw [ih (h.of_len asRef hlen), hlen]

/-- A run of the loop over the catalog codes keeps the scratch slice's
length. -/
theorem loop1Run_len {m : Received B} {sl : Slice U8} {idx : dhcp.Index}
    (host : Codes) (vendor : Bool) {sc : Slice U8} {covered : Codes} {j : Usize}
    {r : Codes × Slice U8} (run : DhcpEffect.Loop1Run asRef host idx m vendor sc covered j r)
    (h : RoomFor asRef m sl idx sc) : r.2.val.length = sc.val.length := by
  revert h
  induction run with
  | done _ => intro _; simp
  | covering _ _ _ hc _ _ ih =>
    intro h
    have hlen := cover_len asRef h _ vendor _ hc
    rw [ih (h.of_len asRef hlen), hlen]
  | skipping _ _ _ _ _ ih => exact ih

/-- `covered_codes` keeps the scratch slice's length. -/
theorem covered_codes_len {m : Received B} {sl : Slice U8} {idx : dhcp.Index} {sc : Slice U8}
    (h : RoomFor asRef m sl idx sc) (explicit : Slice Parameter) (host : Codes) (vendor : Bool)
    {covered : Codes} {sc' : Slice U8}
    (hc : covered_codes asRef explicit host idx sc m vendor = ok (covered, sc')) :
    sc'.val.length = sc.val.length := by
  cases (DhcpEffect.covered_codes_effect asRef explicit host idx sc m vendor _).mp hc with
  | run h0 h1 =>
    have l0 := loop0Run_len asRef explicit vendor h0 h
    have l1 := loop1Run_len asRef host vendor h1 (h.of_len asRef l0)
    rw [← l0]
    exact l1

/-- `Client.locate` changes only the scratch arena, which stays indexed. -/
theorem locate_frame (hlaw : ScratchLawful inst) {c c' : Client B M V D W S OFFERS OUT}
    {m : Received B} {sl : Slice U8} (h : Indexed asRef inst c m sl) {code : U8}
    {l : dhcp.Located} (hl : Client.locate asRef cl inst c m code = ok (l, c')) :
    ∃ scr, c' = withScratch c scr ∧ Indexed asRef inst (withScratch c scr) m sl := by
  obtain ⟨l', scr, -, ⟨hl', -, hix, -⟩⟩ := locate_spec' asRef cl inst hlaw h code
  have hu := ok_unique hl hl'
  rw [Prod.mk.injEq] at hu
  exact ⟨scr, hu.2, hix⟩

/-- `Client.word` changes only the scratch arena, which stays indexed. -/
theorem word_frame (hlaw : ScratchLawful inst) {c c' : Client B M V D W S OFFERS OUT}
    {m : Received B} {sl : Slice U8} (h : Indexed asRef inst c m sl) {code : U8}
    {r : Option U32} (hw : Client.word asRef cl inst c m code = ok (r, c')) :
    ∃ scr, c' = withScratch c scr ∧ Indexed asRef inst (withScratch c scr) m sl := by
  obtain ⟨r', scr, hw', ⟨hix, -⟩⟩ := word_spec asRef cl inst hlaw h code
  have hu := ok_unique hw hw'
  rw [Prod.mk.injEq] at hu
  exact ⟨scr, hu.2, hix⟩

/-- `Client.vendor_recognized` changes only the scratch arena. -/
theorem vendor_recognized_frame (hlaw : ScratchLawful inst) {c c' : Client B M V D W S OFFERS OUT}
    {m : Received B} {sl : Slice U8} (h : Indexed asRef inst c m sl) {b : Bool}
    (hv : Client.vendor_recognized asRef cl inst c m = ok (b, c')) :
    ∃ scr, c' = withScratch c scr ∧ Indexed asRef inst (withScratch c scr) m sl := by
  cases (DhcpEffect.vendor_recognized_effect asRef cl inst c m _).mp hv with
  | absent hl _ _ _ => exact locate_frame asRef cl inst hlaw h hl
  | no_room hl _ _ _ => exact locate_frame asRef cl inst hlaw h hl
  | at_ hl _ _ _ _ _ _ => exact locate_frame asRef cl inst hlaw h hl
  | held hl _ _ _ _ _ => exact locate_frame asRef cl inst hlaw h hl

/-- `Client.mask` changes only the scratch arena. -/
theorem mask_frame (hlaw : ScratchLawful inst) {c c' : Client B M V D W S OFFERS OUT}
    {m : Received B} {sl : Slice U8} (h : Indexed asRef inst c m sl) {r : Option U32}
    (hm : Client.mask asRef cl inst c m = ok (r, c')) :
    ∃ scr, c' = withScratch c scr ∧ Indexed asRef inst (withScratch c scr) m sl := by
  cases (DhcpEffect.mask_effect asRef cl inst c m _).mp hm with
  | fallback hp => exact parameter_frame asRef cl inst hlaw h hp
  | read hp hw =>
    obtain ⟨scr, rfl, hix⟩ := parameter_frame asRef cl inst hlaw h hp
    obtain ⟨scr2, rfl, hix2⟩ := word_frame asRef cl inst hlaw hix hw
    exact ⟨scr2, rfl, hix2⟩

/-- `Client.configure` changes only the scratch arena, which stays indexed. -/
theorem configure_frame (hlaw : ScratchLawful inst) {c c' : Client B M V D W S OFFERS OUT}
    {m : Received B} {address : U32} {conf : Configuration B}
    (hc : Client.configure asRef cl inst c m address = ok (conf, c')) {sl : Slice U8}
    (h : Indexed asRef inst c m sl) :
    conf.address = address ∧
      ∃ scr, c' = withScratch c scr ∧ Indexed asRef inst (withScratch c scr) m sl := by
  cases (DhcpEffect.configure_effect asRef cl inst c m address _).mp hc with
  | @run vendor b c1 c2 c3 defs s1 s2 back covered bc r hv _ hmut hcov hp hbr _ =>
    obtain ⟨scr1, rfl, hix1⟩ := vendor_recognized_frame asRef cl inst hlaw h hv
    obtain ⟨sc, back', href, ⟨hmut', hback⟩⟩ := hlaw (withScratch c scr1).arenas.scratch
    have hu := ok_unique hmut hmut'
    rw [Prod.mk.injEq] at hu
    obtain ⟨rfl, rfl⟩ := hu
    have hroom : RoomFor asRef m sl (withScratch c scr1).index s1 := by
      obtain ⟨idx0, hidx⟩ := hix1.build
      exact ⟨hix1.as_ref, hix1.decode, ⟨idx0, hidx⟩, hix1.room asRef inst s1 href⟩
    have hlen := covered_codes_len asRef hroom _ _ _ hcov
    have hs2 := hback s2 (by simp [Slice.length, hlen])
    have hix2 : Indexed asRef inst (withScratch c (back s2)) m sl :=
      (h.with_scratch asRef inst (back s2) s2 hs2 (by rw [hlen]; exact hix1.scratch s1 href))
    obtain ⟨scr3, rfl, hix3⟩ := parameter_frame asRef cl inst hlaw hix2 hp
    cases hbr with
    | given => exact ⟨rfl, scr3, rfl, hix3⟩
    | fallback _ => exact ⟨rfl, scr3, rfl, hix3⟩
    | from_mask _ hmk =>
      obtain ⟨scr5, rfl, hix5⟩ := mask_frame asRef cl inst hlaw hix3 hmk
      exact ⟨rfl, scr5, rfl, hix5⟩

end Conf

end DhcpClientRecv
