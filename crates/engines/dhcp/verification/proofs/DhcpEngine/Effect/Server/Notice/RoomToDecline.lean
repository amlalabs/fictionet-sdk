import DhcpEngine.Lemmas.Server.Lib

/-! # `notice::State::room_to_decline`, the one place proofs read it

`room_to_decline address`: room to record a DHCPDECLINE of `address`: yes
when a pool leases it (`leased`) or a declined row already holds it
(`declined_row`); else yes when fewer rows than `declined_outside_max`
hold addresses outside every pool (`outside_rows`).

Form: branching (three outcomes). `RoomRun` has one constructor per outcome
and `room_to_decline_effect` is the iff; `room_to_decline_leased`,
`room_to_decline_held` and `room_to_decline_outside` build a run. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerCount

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

/-- A run of `room_to_decline`, one constructor per outcome. -/
inductive RoomRun (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config) (a : U32) :
    Bool → Prop
  /-- A pool leases the address. -/
  | leased (pooled : server.config.leased config.pools a = ok true) : RoomRun inst s config a true
  /-- A declined row holds it. -/
  | held {sd : Slice server.Declined} {p : Usize}
      (pooled : server.config.leased config.pools a = ok false)
      (view : core.convert.AsRef.as_ref inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst
        s.declined = ok sd)
      (row : server.table.declined_row sd s.declined_len a = ok (some p)) :
      RoomRun inst s config a true
  /-- Neither: whether fewer rows than `declined_outside_max` hold addresses
  outside every pool. -/
  | outside {sd : Slice server.Declined} {n : Usize}
      (pooled : server.config.leased config.pools a = ok false)
      (view : core.convert.AsRef.as_ref inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst
        s.declined = ok sd)
      (row : server.table.declined_row sd s.declined_len a = ok none)
      (count : server.table.outside_rows sd s.declined_len config.pools = ok n) :
      RoomRun inst s config a (decide (n < s.declined_outside_max))

/-- The effect lemma of `notice::State::room_to_decline`. -/
theorem room_to_decline_effect (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (a : U32) (v : Bool) :
    server.notice.State.room_to_decline inst s config a = ok v ↔ RoomRun inst s config a v := by
  unfold server.notice.State.room_to_decline
  constructor
  · intro h
    obtain ⟨l, hl, h⟩ := bind_ok_iff.1 h
    cases l with
    | true => cases ok_inj h; exact .leased hl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨sd, hsd, h⟩ := bind_ok_iff.1 h
      obtain ⟨o, hro, h⟩ := bind_ok_iff.1 h
      cases o with
      | some p => cases ok_inj h; exact .held hl hsd hro
      | none =>
        simp only at h
        obtain ⟨n, hn, h⟩ := bind_ok_iff.1 h
        cases ok_inj h; exact .outside hl hsd hro hn
  · intro hr
    cases hr with
    | leased hl => rw [hl, bind_ok]; rfl
    | held hl hsd hro => simp only [hl, bind_ok, Bool.false_eq_true, ↓reduceIte, hsd, hro]
    | outside hl hsd hro hn =>
      simp only [hl, bind_ok, Bool.false_eq_true, ↓reduceIte, hsd, hro, hn]

/-- `room_to_decline` of a leased address. -/
theorem room_to_decline_leased (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (a : U32)
    (hl : server.config.leased config.pools a = ok true) :
    server.notice.State.room_to_decline inst s config a = ok true :=
  (room_to_decline_effect inst s config a true).mpr (.leased hl)

/-- `room_to_decline` of an address a declined row holds. -/
theorem room_to_decline_held (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (a : U32)
    (sd : Slice server.Declined) (p : Usize)
    (hl : server.config.leased config.pools a = ok false)
    (hsd : core.convert.AsRef.as_ref inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst
      s.declined = ok sd)
    (hro : server.table.declined_row sd s.declined_len a = ok (some p)) :
    server.notice.State.room_to_decline inst s config a = ok true :=
  (room_to_decline_effect inst s config a true).mpr (.held hl hsd hro)

/-- `room_to_decline` of another address: whether fewer rows than
`declined_outside_max` hold addresses outside every pool. -/
theorem room_to_decline_outside (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (a : U32)
    (sd : Slice server.Declined) (n : Usize)
    (hl : server.config.leased config.pools a = ok false)
    (hsd : core.convert.AsRef.as_ref inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst
      s.declined = ok sd)
    (hro : server.table.declined_row sd s.declined_len a = ok none)
    (hn : server.table.outside_rows sd s.declined_len config.pools = ok n) :
    server.notice.State.room_to_decline inst s config a = ok (decide (n < s.declined_outside_max))
        :=
  (room_to_decline_effect inst s config a _).mpr (.outside hl hsd hro hn)

end DhcpServerCount
