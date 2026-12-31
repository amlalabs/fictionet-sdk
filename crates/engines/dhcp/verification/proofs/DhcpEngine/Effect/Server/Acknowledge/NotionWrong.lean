import DhcpEngine.Record.Address
import DhcpEngine.Lemmas.Server.Lib

/-! # `acknowledge::State::notion_wrong`, the one place proofs read it

`notion_wrong pool key row a`: for an INIT-REBOOT request, whether the
client's notion of its address is wrong (RFC 2131 section 4.3.2). Never
for a binding owned elsewhere (`owned_elsewhere` at the server's second,
`now_s`); yes when the client's row (`Server::row`) holds another address;
else unless `a` is in the pool's range (`in_range`) or still the client's
active lease (`active`), and available (`available`).

Form: branching (three outcomes). `NotionRun` has one constructor per
outcome and `notion_wrong_effect` is the iff. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect
open DhcpAddress (num)

set_option autoImplicit false

namespace DhcpServerAck

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

/-- A run of `notion_wrong`, one constructor per outcome. -/
inductive NotionRun (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (pool : Usize) (key : server.Key) (row : Usize) (a : U32) : Bool → Prop
  /-- The binding is owned elsewhere: no. -/
  | owned {b : server.Binding} {t : U64}
      (read : server.receive.State.row inst s row = ok b)
      (now : server.receive.State.now_s inst s = ok t)
      (elsewhere : server.acknowledge.owned_elsewhere config b t = ok true) :
      NotionRun inst s config pool key row a false
  /-- The row holds another address: yes. -/
  | moved {b : server.Binding} {t : U64}
      (read : server.receive.State.row inst s row = ok b)
      (now : server.receive.State.now_s inst s = ok t)
      (elsewhere : server.acknowledge.owned_elsewhere config b t = ok false)
      (differs : num b.address ≠ a) :
      NotionRun inst s config pool key row a true
  /-- The row holds `a`: unless `a` is in range or the active lease, and
  available. -/
  | same {b : server.Binding} {t : U64} {p : server.config.PoolRow} {held inRange v : Bool}
      (read : server.receive.State.row inst s row = ok b)
      (now : server.receive.State.now_s inst s = ok t)
      (elsewhere : server.acknowledge.owned_elsewhere config b t = ok false)
      (holds : num b.address = a)
      (pool_ : Slice.index_usize config.pools pool = ok p)
      (active : server.table.active b t = ok held)
      (range : server.receive.in_range p a = ok inRange)
      (available : server.receive.State.available inst s pool key a = ok v) :
      NotionRun inst s config pool key row a (!((inRange || held) && v))

/-- The effect lemma of `acknowledge::State::notion_wrong`. -/
theorem notion_wrong_effect (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (pool : Usize) (key : server.Key) (row : Usize) (a : U32) (res : Bool) :
    server.acknowledge.State.notion_wrong inst s config pool key row a = ok res ↔
      NotionRun inst s config pool key row a res := by
  unfold server.acknowledge.State.notion_wrong
  simp only [DhcpAddress.to_bits_eq, bind_ok]
  constructor
  · intro h
    obtain ⟨b, hb, h⟩ := bind_ok_iff.1 h
    obtain ⟨t, ht, h⟩ := bind_ok_iff.1 h
    obtain ⟨e, he, h⟩ := bind_ok_iff.1 h
    cases e
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      by_cases hd : num b.address = a
      · simp only [hd, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨p, hp, h⟩ := bind_ok_iff.1 h
        obtain ⟨held, hh, h⟩ := bind_ok_iff.1 h
        obtain ⟨rng, hr, h⟩ := bind_ok_iff.1 h
        obtain ⟨v, hv, h⟩ := bind_ok_iff.1 h
        cases ok_inj h
        rw [decide_not, Bool.decide_eq_true]
        exact .same hb ht he hd hp hh hr hv
      · simp only [bne_iff_ne, ne_eq, hd, not_false_eq_true, ↓reduceIte] at h
        cases ok_inj h
        exact .moved hb ht he hd
    · simp only [↓reduceIte] at h
      cases ok_inj h
      exact .owned hb ht he
  · intro hr
    cases hr with
    | owned hb ht he => simp only [hb, bind_ok, ht, he, ↓reduceIte]
    | moved hb ht he hd =>
      simp only [hb, bind_ok, ht, he, Bool.false_eq_true, ↓reduceIte, bne_iff_ne, ne_eq, hd,
        not_false_eq_true]
    | same hb ht he hd hp hh hr hv =>
      simp only [hb, bind_ok, ht, he, Bool.false_eq_true, ↓reduceIte, hd, bne_self_eq_false, hp,
        hh, hr, hv, decide_not, Bool.decide_eq_true]

end DhcpServerAck
