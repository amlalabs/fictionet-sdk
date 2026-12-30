import DhcpEngine.Record.Address
import FictionetEngineDhcp.Groups.Client_bind
import DhcpEngine.Effect.Result

/-! # `Client::bind`, the one place proofs read it

Form: Run + iff (`BindRun`, `bind_effect`).

`bind` takes the candidate lease as the client's lease (RFC 2131 §4.4.1,
BOUND): nothing retransmitted, the remembered lease and chosen offer
dropped, the offer table emptied (`Client.clear_offers`), the
configuration noticed (`Client.notice`), the address announced
(`Client.push`), and, when the address differs from the one held before,
the change noticed. The address held before is then forgotten.

`bind_effect` states a run as `BindRun`; `BindAnnounce` is its last part,
the notice of a changed address. It is the only proof that unfolds
`Client.bind`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M O Q V W S : Type _}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M B O Q V W S)

/-- The last part of a bind: a notice when the address held before differs
from the lease's. -/
inductive BindAnnounce (address : core.net.ip_addr.Ipv4Addr) (c : Client B M O Q V W S) :
    Client B M O Q V W S → Prop
  | first (previous : c.previous_address = none) :
      BindAnnounce address c { c with previous_address := none }
  | same {old : core.net.ip_addr.Ipv4Addr} (previous : c.previous_address = some old)
      (eq : old = address) :
      BindAnnounce address c { c with previous_address := none }
  | changed {old : core.net.ip_addr.Ipv4Addr} {c₁ : Client B M O Q V W S}
      (previous : c.previous_address = some old) (ne : old ≠ address)
      (notice : Client.notice asRef cl inst { c with previous_address := none }
        (Notice.AddressChanged old address) = ok c₁) :
      BindAnnounce address c c₁

/-- A run of `Client::bind`: one constructor per outcome. -/
inductive BindRun (c : Client B M O Q V W S) : Client B M O Q V W S → Prop
  /-- No candidate: nothing to bind. -/
  | none (candidate : c.candidate = none) : BindRun c { c with candidate := none }
  /-- The candidate bound. -/
  | some {l : Lease B} {conf : Configuration B} {c₁ c₂ c₃ c₄ : Client B M O Q V W S}
      (candidate : c.candidate = some l)
      (clone : Configuration.Insts.CoreCloneClone.clone cl l.configuration = ok conf)
      (clear : Client.clear_offers asRef cl inst
        { c with next_at := none, phase := Phase.Bound, lease := some l, candidate := none,
                 chosen := none, remembered := none } = ok c₁)
      (notice : Client.notice asRef cl inst { c₁ with choose_at := none }
        (Notice.Initialized conf) = ok c₂)
      (push : Client.push asRef cl inst c₂ (Output.AnnounceAddress l.configuration.address) =
        ok c₃)
      (announce : BindAnnounce asRef cl inst l.configuration.address c₃ c₄) :
      BindRun c c₄

/-- The effect lemma of `Client::bind`. -/
theorem bind_effect (c c' : Client B M O Q V W S) :
    Client.bind asRef cl inst c = ok c' ↔ BindRun asRef cl inst c c' := by
  constructor
  · intro h
    unfold Client.bind at h
    simp only [core.option.Option.take, DhcpAddress.to_bits_eq, bind_ok] at h
    cases hc : c.candidate with
    | none =>
      simp only [hc] at h
      rw [← ok_inj h]
      exact .none hc
    | some l =>
      simp only [hc] at h
      obtain ⟨conf, hconf, h⟩ := bind_eq_ok.mp h
      obtain ⟨c₁, h1, h⟩ := bind_eq_ok.mp h
      obtain ⟨c₂, h2, h⟩ := bind_eq_ok.mp h
      obtain ⟨c₃, h3, h⟩ := bind_eq_ok.mp h
      refine .some hc hconf h1 h2 h3 ?_
      cases hp : c₃.previous_address with
      | none =>
        simp only [hp] at h
        rw [← ok_inj h]
        exact .first hp
      | some old =>
        simp only [hp] at h
        by_cases hne : old = l.configuration.address
        · simp only [uncurry_apply_pair, hne, bne_self_eq_false, Bool.false_eq_true,
            ↓reduceIte] at h
          rw [← ok_inj h]
          exact .same hp hne
        · have hb : (DhcpAddress.num old != DhcpAddress.num l.configuration.address) = true := by
            simp [hne]
          simp only [uncurry_apply_pair, hb, ↓reduceIte] at h
          exact .changed hp hne h
  · intro run
    unfold Client.bind
    simp only [DhcpAddress.to_bits_eq, bind_ok]
    cases run with
    | none hc =>
      simp only [hc]
      rfl
    | some hc hconf h1 h2 h3 ha =>
      simp only [hc]
      refine bind_eq_ok.mpr ⟨_, hconf, bind_eq_ok.mpr ⟨_, h1, bind_eq_ok.mpr ⟨_, h2,
        bind_eq_ok.mpr ⟨_, h3, ?_⟩⟩⟩⟩
      cases ha with
      | first hp => rw [hp]; rfl
      | same hp he =>
        simp only [hp, core.option.Option.take, uncurry_apply_pair, he, bne_self_eq_false,
          Bool.false_eq_true, ↓reduceIte]
      | changed hp hne hn =>
        have hb : (_ != _) = true := bne_iff_ne.mpr (mt DhcpAddress.num_inj.mp hne)
        simp only [hp, core.option.Option.take, uncurry_apply_pair, hb, ↓reduceIte, hn]

end DhcpEffect
