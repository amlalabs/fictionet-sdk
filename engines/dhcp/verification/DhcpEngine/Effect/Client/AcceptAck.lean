import FictionetEngineDhcp.Groups.Client_awaits_check
import DhcpEngine.Effect.Result
import DhcpEngine.Record.Build
import FictionetEngineDhcp.Groups.Client_accept_ack

/-! # `Client::accept_ack`, the one place proofs read it

Form: Run + iff (`AcceptAckRun`, `accept_ack_effect`).

`accept_ack` takes a DHCPACK's lease (RFC 2131 §4.4.1). A lease already
ended restarts the client (`Client.restart`), or expires the lease it held
(`Client.expire`). A live one has its default timers fuzzed
(`Client.fuzz`), its configuration read (`Client.configure`), one entropy
word spent, its vendor notices queued (`Client.vendor_notices`), and is then
held for its address check (`Client.hold_candidate`) or bound
(`Client.bind_ack`), as `Client.awaits_check` says (`AcceptTake`).
`accept_ack_effect` states a run as `AcceptAckRun`; it is the only proof
that unfolds `Client.accept_ack`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- The lease an accepted DHCPACK makes: its configuration, the fuzzed
times, and the moment the request went out. -/
def ackLease (conf : Configuration B) (fuzzed : Times) (origin : U64) : Lease B :=
  DhcpBuild.lease conf fuzzed.server origin fuzzed.t1 fuzzed.t2 fuzzed.expires

/-- What the client does with the lease once its vendor notices are queued. -/
inductive AcceptTake (c : Client B M V D W S OFFERS OUT) (l : Lease B) :
    Bool → Client B M V D W S OFFERS OUT → Prop
  | hold {c' : Client B M V D W S OFFERS OUT}
      (hold : Client.hold_candidate asRef cl inst c l = ok c') : AcceptTake c l true c'
  | bind {c' : Client B M V D W S OFFERS OUT}
      (bind : Client.bind_ack asRef cl inst c l = ok c') : AcceptTake c l false c'

/-- A run of `Client::accept_ack`: one constructor per outcome. -/
inductive AcceptAckRun (c : Client B M V D W S OFFERS OUT) (entropy : E) (m : Received B)
    (facts : Facts) (times : Times) : Client B M V D W S OFFERS OUT → Prop
  | restarted {c' : Client B M V D W S OFFERS OUT}
      (ended : reached c.now times.expires = ok true) (held : c.lease = none)
      (restart : Client.restart asRef cl inst EInst { c with nak_backoff_ms := 0#u64 } entropy
        0#u64 = ok c') :
      AcceptAckRun c entropy m facts times c'
  | expired {c' : Client B M V D W S OFFERS OUT}
      (ended : reached c.now times.expires = ok true) (l : Lease B) (held : c.lease = some l)
      (expire : Client.expire asRef cl inst EInst { c with nak_backoff_ms := 0#u64 } entropy
        l.configuration.address = ok c') :
      AcceptAckRun c entropy m facts times c'
  | live {c' : Client B M V D W S OFFERS OUT}
      (live : reached c.now times.expires = ok false)
      (fuzzed : Times)
      (fuzz : Client.fuzz asRef cl inst EInst { c with nak_backoff_ms := 0#u64 } entropy facts
        times = ok fuzzed)
      (conf : Configuration B) (c1 : Client B M V D W S OFFERS OUT)
      (configure : Client.configure asRef cl inst { c with nak_backoff_ms := 0#u64 } m
        m.reading.header.yiaddr = ok (conf, c1))
      (i : U64) (spent : i.val = c1.entropy_index.val + 1)
      (c2 : Client B M V D W S OFFERS OUT)
      (notices : Client.vendor_notices asRef cl inst { c1 with entropy_index := i } m = ok c2)
      (aw : Bool) (awaits : Client.awaits_check asRef cl inst c2 = ok aw)
      (take : AcceptTake asRef cl inst c2 (ackLease conf fuzzed c1.request_at) aw c') :
      AcceptAckRun c entropy m facts times c'

/-- The effect lemma of `Client::accept_ack`. -/
theorem accept_ack_effect (c : Client B M V D W S OFFERS OUT) (entropy : E) (m : Received B)
    (facts : Facts) (times : Times) (r : Client B M V D W S OFFERS OUT) :
    Client.accept_ack asRef cl inst EInst c entropy m facts times = ok r ↔
      AcceptAckRun asRef cl inst EInst c entropy m facts times r := by
  unfold Client.accept_ack
  constructor
  · intro h
    obtain ⟨b, hb, h⟩ := bind_eq_ok.mp h
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨fz, hfz, h⟩ := bind_eq_ok.mp h
      obtain ⟨⟨conf, c1⟩, hcf, h⟩ := bind_eq_ok.mp h
      obtain ⟨i, hi, h⟩ := bind_eq_ok.mp h
      obtain ⟨c2, hvn, h⟩ := bind_eq_ok.mp h
      obtain ⟨aw, haw, h⟩ := bind_eq_ok.mp h
      have hiv : i.val = c1.entropy_index.val + 1 := by rw [add_val hi]; rfl
      cases aw
      · simp only [Bool.false_eq_true, ↓reduceIte] at h
        exact .live hb fz hfz conf c1 hcf i hiv c2 hvn false haw (.bind h)
      · simp only [↓reduceIte] at h
        exact .live hb fz hfz conf c1 hcf i hiv c2 hvn true haw (.hold h)
    · simp only [↓reduceIte] at h
      obtain ⟨⟨o, old⟩, hp, h⟩ := bind_eq_ok.mp h
      rw [uncurry_apply_pair] at h
      cases hc : c.lease with
      | none =>
        rw [hc] at hp
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hp)
        have hself : { c with nak_backoff_ms := 0#u64, lease := none } =
            { c with nak_backoff_ms := 0#u64 } := by rw [← hc]
        rw [hself] at h
        exact .restarted hb hc h
      | some l =>
        rw [hc] at hp
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hp)
        have hself : { c with nak_backoff_ms := 0#u64, lease := some l } =
            { c with nak_backoff_ms := 0#u64 } := by rw [← hc]
        rw [hself] at h
        exact .expired hb l hc h
  · intro run
    match run with
    | .restarted (ended := hb) (held := hl) (restart := hrs) =>
      refine bind_eq_ok.mpr ⟨true, hb, ?_⟩
      simp only [↓reduceIte]
      refine bind_eq_ok.mpr ⟨(c.lease, none), by simp [hl], ?_⟩
      exact hrs
    | .expired (ended := hb) (l := l) (held := hl) (expire := hex) =>
      refine bind_eq_ok.mpr ⟨true, hb, ?_⟩
      simp only [↓reduceIte]
      refine bind_eq_ok.mpr ⟨(c.lease, some l.configuration.address), by simp [hl], ?_⟩
      exact hex
    | .live (live := hb) (fuzzed := fz) (fuzz := hfz) (conf := conf) (c1 := c1) (configure := hcf)
        (i := i) (spent := hi) (c2 := c2) (notices := hvn) (aw := aw) (awaits := haw)
        (take := take) =>
      refine bind_eq_ok.mpr ⟨false, hb, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine bind_eq_ok.mpr ⟨fz, hfz, ?_⟩
      refine bind_eq_ok.mpr ⟨(conf, c1), hcf, ?_⟩
      rw [uncurry_apply_pair]
      refine bind_eq_ok.mpr ⟨i, (u64_add_iff _ _ _).mpr (by rw [hi]; rfl), ?_⟩
      refine bind_eq_ok.mpr ⟨c2, hvn, ?_⟩
      refine bind_eq_ok.mpr ⟨aw, haw, ?_⟩
      match take with
      | .hold (hold := h) => simp only [↓reduceIte]; exact h
      | .bind (bind := h) => simp only [Bool.false_eq_true, ↓reduceIte]; exact h

end DhcpEffect
