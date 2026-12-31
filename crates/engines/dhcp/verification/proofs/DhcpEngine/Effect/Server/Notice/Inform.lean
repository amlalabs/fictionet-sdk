import DhcpEngine.Lemmas.Server.Lib
import DhcpEngine.Lemmas.Server.Select.Items

/-! # `notice::State::inform`, the one place proofs read it

`inform request out`: silent for a 'ciaddr' of 0 and for one no pool holds
(`pool_of`); refused for a client identifier longer than
`client_id_bytes_max`; otherwise `parameters_only` over that pool with the
client's key (`Request::key` on the joined arena) and no stored
parameters, a reply when it writes one and silent when not (RFC 2131
sections 3.4 and 4.3.5). `inform_effect`: `inform` answers exactly as an
`InformRun` says.

Form: branching (four outcomes). `InformRun` has one constructor per outcome
and `inform_effect` is the iff. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerInform

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

/-- What `inform` answers for `parameters_only`'s answer. -/
def informOutcome : Option (Usize × server.Dest) → server.Outcome
  | none => .Silent
  | some (len, dest) => .Reply len dest

/-- A run of `inform`, one constructor per outcome. -/
inductive InformRun (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (r : server.request.Request) (out : Slice U8) : server.Outcome → Slice U8 → Prop
  /-- 'ciaddr' is 0: silent. -/
  | unaddressed (zero : r.header.ciaddr = 0#u32) : InformRun inst s config r out .Silent out
  /-- No pool holds 'ciaddr': silent. -/
  | no_pool (nonzero : r.header.ciaddr ≠ 0#u32)
      (pool : server.config.pool_of config.pools r.header.ciaddr = ok none) :
      InformRun inst s config r out .Silent out
  /-- The client identifier is longer than `client_id_bytes_max`: refused. -/
  | long (nonzero : r.header.ciaddr ≠ 0#u32) (p : Usize)
      (pool : server.config.pool_of config.pools r.header.ciaddr = ok (some p))
      (long : r.client_id.length > config.rules.client_id_bytes) :
      InformRun inst s config r out .Refused out
  /-- `parameters_only` over the pool: its answer. -/
  | answered (nonzero : r.header.ciaddr ≠ 0#u32) (p : Usize)
      (pool : server.config.pool_of config.pools r.header.ciaddr = ok (some p))
      (fits : ¬ r.client_id.length > config.rules.client_id_bytes)
      (j : Slice U8)
      (joined : inst.coreconvertAsRefSelf_JoinedSliceU8Inst.as_ref s.joined = ok j)
      (k : server.Key) (key : server.request.Request.key r j = ok k)
      (res : Option (Usize × server.Dest)) (out1 : Slice U8)
      (params : server.receive.parameters_only config r j p k server.Params.EMPTY out =
        ok (res, out1)) :
      InformRun inst s config r out (informOutcome res) out1

theorem inform_to_run (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (r : server.request.Request) (out : Slice U8) (o : server.Outcome) (out' : Slice U8)
    (h : server.notice.State.inform inst s config r out = ok (o, out')) :
    InformRun inst s config r out o out' := by
  unfold server.notice.State.inform at h
  by_cases hz : r.header.ciaddr = 0#u32
  · simp only [eq_true hz, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .unaddressed hz
  simp only [eq_false hz, ↓reduceIte] at h
  obtain ⟨po, hpo, h⟩ := bind_ok_iff.1 h
  cases po with
  | none =>
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .no_pool hz hpo
  | some p =>
    simp only at h
    by_cases hlong : r.client_id.length > config.rules.client_id_bytes
    · simp only [eq_true hlong, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .long hz p hpo hlong
    simp only [eq_false hlong, ↓reduceIte] at h
    obtain ⟨j, hj, h⟩ := bind_ok_iff.1 h
    obtain ⟨k, hk, h⟩ := bind_ok_iff.1 h
    obtain ⟨⟨res, out1⟩, hq, h⟩ := bind_ok_iff.1 h
    cases res with
    | none =>
      change ok (server.Outcome.Silent, out1) = ok (o, out') at h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .answered hz p hpo hlong j hj k hk none out1 hq
    | some ld =>
      obtain ⟨len, dest⟩ := ld
      change ok (server.Outcome.Reply len dest, out1) = ok (o, out') at h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .answered hz p hpo hlong j hj k hk (some (len, dest)) out1 hq

theorem inform_of_run (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (r : server.request.Request) (out : Slice U8) (o : server.Outcome) (out' : Slice U8)
    (hr : InformRun inst s config r out o out') :
    server.notice.State.inform inst s config r out = ok (o, out') := by
  unfold server.notice.State.inform
  cases hr with
  | unaddressed hz => simp only [eq_true hz, ↓reduceIte]
  | no_pool hz hp => simp only [eq_false hz, ↓reduceIte, hp, bind_ok]
  | long hz p hp hlong => simp only [eq_false hz, ↓reduceIte, hp, bind_ok, eq_true hlong]
  | answered hz p hp hle j hj k hk res out1 hq =>
    simp only [eq_false hz, ↓reduceIte, hp, bind_ok, eq_false hle, hj, hk]
    rw [hq, DhcpServerDraft.bind_ok₂]
    cases res with
    | none => rfl
    | some ld => obtain ⟨len, dest⟩ := ld; rfl

/-- The effect lemma of `notice::State::inform`. -/
theorem inform_effect (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (r : server.request.Request) (out : Slice U8) (o : server.Outcome) (out' : Slice U8) :
    server.notice.State.inform inst s config r out = ok (o, out') ↔ InformRun inst s config r out o
        out' :=
  ⟨inform_to_run inst s config r out o out', inform_of_run inst s config r out o out'⟩

end DhcpServerInform
