import TlsInvariant

/-! # Every local key share comes from a generated private value

RFC 8446 section 4.2.8: a client sends key shares for private values it
generated itself. The engine creates a share only in `Step.share`, from
`Crypto.privateKey` of fresh seed material, and otherwise only keeps or
clears its shares. `Reachable.sharesGenerated` says every reachable state's
shares are of that form, for configured groups. The sender proof of
`Tls.ClientHelloOk` reads it (`SentHello.clientHelloOk`).
-/

namespace TlsEngine

/-- Each local share's private value is `privateKey` of some seed. -/
def Generated (k : Crypto) (c : State) : Prop :=
  ∀ p ∈ c.localShares, ∃ seed, p.2 = k.privateKey p.1 seed

/-- The local key shares hold private values generated for configured
groups (RFC 8446 section 4.2.8: the client generates its own shares). -/
def SharesGenerated (k : Crypto) (cfg : Config) (c : State) : Prop :=
  ∀ p ∈ c.localShares, p.1 ∈ cfg.groups ∧ ∃ seed, p.2 = k.privateKey p.1 seed

theorem Generated.erase (k : Crypto) (c : State) : Generated k (erase c) :=
  fun _ h => by simp [TlsEngine.erase] at h

theorem Generated.abort {w : Codec} {k : Crypto} {cfg : Config} {c d : State} {a : UInt8}
    {effects : List Effect} (abort : Abort w k cfg c a d effects) : Generated k d := by
  rw [abort.erased]
  exact Generated.erase k c

theorem Generated.same {k : Crypto} {c d : State} (same : SameButWrite c d)
    (g : Generated k c) : Generated k d := by
  rw [same]
  exact g

theorem applyMessage_generated (w : Codec) (k : Crypto) (cfg : Config) (c : State)
    (s : Side) (m : Body) (g : Generated k c) : Generated k (applyMessage w k cfg c s m) := by
  cases m with
  | serverHello sh =>
    simp only [applyMessage, installHandshake]
    (repeat' split) <;> first | exact g | exact fun _ h => by cases h
  | certificate cert =>
    simp only [applyMessage, startResponse]
    (repeat' split) <;> exact g
  | _ =>
    simp only [applyMessage, installEarly, installApplication, setTraffic]
    (repeat' split) <;> exact g

theorem Generated.commit {w : Codec} {k : Crypto} {cfg : Config} {c : State} {s : Side}
    {m : Body} {phase : Phase} (g : Generated k c) :
    Generated k (commitMessage w k cfg c s m phase) :=
  (commitMessage_proj (Generated k) (fun _ _ => rfl) (fun _ _ _ => rfl)
    w k cfg c s m phase).mpr (applyMessage_generated w k cfg c s m g)

theorem Generated.consume {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {bytes : Bytes} {effects : List Effect} {work : Nat} (g : Generated k c)
    (consumed : Consume w k cfg c bytes d effects work) : Generated k d := by
  induction consumed with
  | empty c => exact g
  | «prefix» c bytes _ _ => exact g
  | message _ _ _ _ _ _ _ _ _ _ _ _ received _ ih =>
    cases received
    exact ih g.commit
  | malformed _ _ _ _ _ _ _ _ abort => exact Generated.abort abort
  | unknown _ _ _ _ _ _ _ _ abort => exact Generated.abort abort
  | rejected _ _ _ _ _ _ _ _ _ _ _ abort => exact Generated.abort abort
  | boundary _ _ _ _ _ _ _ _ _ _ _ abort => exact Generated.abort abort
  | optional _ _ _ _ _ _ _ _ _ _ _ abort => exact Generated.abort abort

theorem Generated.deliver {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {kind : UInt8} {bytes : Bytes} {effects : List Effect} (g : Generated k c)
    (delivered : Deliver w k cfg c kind bytes d effects) : Generated k d := by
  cases delivered
  case handshake =>
    rename_i consumed
    exact g.consume consumed
  case fatal => exact Generated.erase k c
  case rejected => exact Generated.abort (by assumption)
  all_goals exact g

theorem Generated.bumpRead {k : Crypto} {cfg : Config} {c : State} (g : Generated k c) :
    Generated k (bumpRead cfg c) := by
  unfold TlsEngine.bumpRead
  split <;> exact g

theorem Generated.receiveRecord {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {r : TLSPlaintext} {effects : List Effect} (g : Generated k c)
    (received : ReceiveRecord w k cfg c r d effects) : Generated k d := by
  cases received
  case plain =>
    rename_i delivered
    exact g.deliver delivered
  case encrypted =>
    rename_i delivered
    exact Generated.deliver (Generated.bumpRead (cfg := cfg) (c := { c with earlySkipEnded := true }) g)
      delivered
  case handshakeAlert =>
    rename_i delivered
    exact Generated.deliver (c := { c with read := bump c.read }) g delivered
  case badHeader => exact Generated.abort (by assumption)
  case badMac => exact Generated.abort (by assumption)
  case badHandshakeAlert => exact Generated.abort (by assumption)
  case badInner => exact Generated.abort (by assumption)
  case skipExceeded => exact Generated.abort (by assumption)
  case exhausted => exact Generated.abort (by assumption)
  all_goals exact g

theorem Generated.localFlight {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {messages : List Body} {effects : List Effect} (g : Generated k c)
    (flight : LocalFlight w k cfg c messages d effects) : Generated k d := by
  induction flight with
  | last => exact g.commit
  | more _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih g.commit

/-- Every engine step keeps every local share's private value generated. -/
theorem Generated.step {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {input : Input} {effects : List Effect} (g : Generated k c)
    (step : Step w k cfg c input d effects) : Generated k d := by
  cases step
  case receive =>
    rename_i received
    exact g.receiveRecord received
  case malformedRecord => exact Generated.abort (by assumption)
  case send =>
    rename_i chunks _ emit
    exact emit.preserve _ (fun _ _ h => h) (g.same chunks.same).commit
  case sendFlight =>
    rename_i planned sent _ _ _ _ _ _ flight _ _ emit
    have same : SameButWrite planned (sentFlight c planned sent) := rfl
    exact emit.preserve _ (fun _ _ h => h) ((g.localFlight flight).same same)
  case abortNegotiation => exact Generated.abort (by assumption)
  case invalidSelectedBinder => exact Generated.abort (by assumption)
  case invalidSelectedBinderFlight => exact Generated.abort (by assumption)
  case share =>
    intro p inShares
    rcases List.mem_append.mp inShares with kept | new
    · exact g p (List.mem_filter.mp kept).1
    · simp only [List.mem_singleton] at new
      subst new
      exact ⟨_, rfl⟩
  case application =>
    have record := ‹SendRecord _ _ _ _ _ _ _ _›
    exact g.same record.same
  case earlyApplication =>
    have record := ‹SendRecord _ _ _ _ _ _ _ _›
    have after := g.same record.same
    exact after
  case close =>
    have record := ‹SendRecord _ _ _ _ _ _ _ _›
    have after := g.same record.same
    exact after
  case cancel =>
    have record := ‹SendRecord _ _ _ _ _ _ _ _›
    have after := g.same record.same
    exact after
  case truncatedEnd => exact Generated.erase k c
  case transportFailure => exact Generated.erase k c
  case internalFailure => exact Generated.abort (by assumption)
  all_goals exact g

/-- RFC 8446 section 4.2.8: every reachable state's local key shares hold
private values generated from seed material, for configured groups. -/
theorem Reachable.sharesGenerated {w : Codec} {k : Crypto} {cfg : Config}
    {e : Endpoint} (reach : Reachable w k cfg e) : SharesGenerated k cfg e.connection := by
  have g : Generated k e.connection := by
    induction reach with
    | initial => exact fun _ h => by cases h
    | step _ transition ih =>
      cases transition
      case input => exact ih.step ‹Step _ _ _ _ _ _ _›
      all_goals exact ih
  obtain ⟨⟨_, _, bounded⟩, _⟩ := Reachable.inv reach
  obtain ⟨_, _, _, _, _, _, groups, _⟩ := bounded
  exact fun p hp => ⟨groups p hp, g p hp⟩

end TlsEngine
