import QuicEndpointIssue
import QuicEndpointWork
import CryptoSpec.AeadValid

/-!
# Witnesses for connection ID issuance (review S4, S6)

1. A source instance (`source`) meets every `Crypto` field: connection IDs are
   the index as 8 big-endian bytes, `idSpace = 2^64`, and a reset token is the
   ID padded with zeros to 16 bytes, so both are one-to-one below `idSpace`.
2. Two issues (`issueRun`, `two_issues`): a client binding opens, takes the
   server's Initial, processes it, checks the server's parameters and issues
   two IDs; `fresh_never_repeats` shows the run's three IDs and their tokens
   differ.
5. Exhaustion: a state whose counter is at `idSpace` has no `.issueId` and no
   `.issuePreferred` operation.
-/

namespace QuicEndpointSpec.IssueWitness

open QuicEndpointSpec

/-- `n` as 8 big-endian bytes. -/
def be8 (n : Nat) : Bytes :=
  [n / 72057594037927936, n / 281474976710656, n / 1099511627776, n / 4294967296,
    n / 16777216, n / 65536, n / 256, n].map UInt8.ofNat

theorem be8_length (n : Nat) : (be8 n).length = 8 := by simp [be8]

theorem be8_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (e : be8 a = be8 b) : a = b := by
  simp only [be8, List.map_cons, List.map_nil, List.cons.injEq] at e
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, -⟩ := e
  have t1 := congrArg UInt8.toNat e1
  have t2 := congrArg UInt8.toNat e2
  have t3 := congrArg UInt8.toNat e3
  have t4 := congrArg UInt8.toNat e4
  have t5 := congrArg UInt8.toNat e5
  have t6 := congrArg UInt8.toNat e6
  have t7 := congrArg UInt8.toNat e7
  have t8 := congrArg UInt8.toNat e8
  simp only [UInt8.toNat_ofNat'] at t1 t2 t3 t4 t5 t6 t7 t8
  simp only [Nat.reducePow] at ha hb t1 t2 t3 t4 t5 t6 t7 t8
  omega

/-- The ID padded with zeros and cut to 16 bytes. -/
def pad16 (id : Bytes) : Bytes := (id ++ List.replicate 16 0).take 16

theorem pad16_be8 (n : Nat) : pad16 (be8 n) = be8 n ++ List.replicate 8 0 := by
  simp [pad16, List.take_append, be8_length]

/-- `n` in unary: `n` ones, then a zero. Prefix-free. -/
def unary (n : Nat) : Bytes := List.replicate n 1 ++ [0]

theorem unary_cancel : ∀ {a b : Nat} {x y : Bytes}, unary a ++ x = unary b ++ y → a = b ∧ x = y
  | 0, 0, x, y, h => by simpa [unary] using h
  | 0, b + 1, x, y, h => by simp [unary, List.replicate_succ] at h
  | a + 1, 0, x, y, h => by simp [unary, List.replicate_succ] at h
  | a + 1, b + 1, x, y, h => by
    simp only [unary, List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
    have := unary_cancel (a := a) (b := b) (x := x) (y := y) (by simpa [unary] using h)
    exact ⟨by omega, this.2⟩

/-- A byte field: its length in unary, then its bytes. Prefix-free. -/
def field (l : Bytes) : Bytes := unary l.length ++ l

theorem field_cancel {l l' x y : Bytes} (h : field l ++ x = field l' ++ y) : l = l' ∧ x = y := by
  simp only [field, List.append_assoc] at h
  obtain ⟨len, rest⟩ := unary_cancel h
  exact List.append_inj rest len

def kindCode : TokenKind → Nat
  | .retry => 0
  | .newToken => 1

def versionCode : Version → Nat
  | .v1 => 0
  | .v2 => 1

def portCode : Option (Fin 65536) → Nat
  | none => 0
  | some p => p.val + 1

theorem kindCode_inj {a b : TokenKind} (h : kindCode a = kindCode b) : a = b := by
  cases a <;> cases b <;> simp_all [kindCode]

theorem versionCode_inj {a b : Version} (h : versionCode a = versionCode b) : a = b := by
  cases a <;> cases b <;> simp_all [versionCode]

theorem portCode_inj {a b : Option (Fin 65536)} (h : portCode a = portCode b) : a = b := by
  cases a <;> cases b <;> simp_all [portCode]
  exact Fin.ext h

/-- A token: every claim and the nonce, each prefix-free. -/
def token (c : TokenClaims) (n : Nat) : Bytes :=
  unary (kindCode c.kind) ++ (unary (versionCode c.version) ++ (field c.address ++
    (unary (portCode c.port) ++ (unary c.expires ++ (field c.original ++
    (field c.retrySource ++ (field c.initialSource ++ unary n)))))))

theorem token_inj {c d : TokenClaims} {a b : Nat} (e : token c a = token d b) : c = d ∧ a = b := by
  obtain ⟨ck, cv, ca, cp, ce, co, cr, ci⟩ := c
  obtain ⟨dk, dv, da, dp, de, dor, dr, di⟩ := d
  simp only [token] at e
  obtain ⟨k, e⟩ := unary_cancel e
  obtain ⟨v, e⟩ := unary_cancel e
  obtain ⟨ad, e⟩ := field_cancel e
  obtain ⟨p, e⟩ := unary_cancel e
  obtain ⟨x, e⟩ := unary_cancel e
  obtain ⟨o, e⟩ := field_cancel e
  obtain ⟨r, e⟩ := field_cancel e
  obtain ⟨i, e⟩ := field_cancel e
  have n := (unary_cancel (x := []) (y := []) (by simpa using e)).1
  rw [kindCode_inj k, versionCode_inj v, portCode_inj p, ad, x, o, r, i]
  exact ⟨rfl, n⟩

open Classical in
noncomputable def claimsOf (t : Bytes) : Option TokenClaims :=
  if h : ∃ p : TokenClaims × Nat, token p.1 p.2 = t then some (Classical.choose h).1 else none

theorem claimsOf_token (c : TokenClaims) (n : Nat) : claimsOf (token c n) = some c := by
  have h : ∃ p : TokenClaims × Nat, token p.1 p.2 = token c n := ⟨(c, n), rfl⟩
  rw [claimsOf, dite_eq_left_of_eq_true (eq_true h)]
  exact congrArg some (token_inj (Classical.choose_spec h)).1

theorem claimsOf_nil : claimsOf [] = none := by
  simp [claimsOf, token, unary]

theorem retry_tag_length (key nonce aad : Bytes) : (retryAead key nonce aad []).length = 16 := by
  simp only [retryAead, List.length_map]
  rw [(CryptoSpec.gcmSeal_length_recover CryptoSpec.aes128 CryptoSpec.length_aesCipher _ _ _ _).1]
  simp [QuicSpec.toWire]

/-- Witness 1: a source meeting every `Crypto` field. -/
noncomputable def source : Crypto where
  connectionId := be8
  destinationId := be8
  resetToken := pad16
  retryTag v unused dcid scid tok original :=
    retryAead (QuicSpec.retryKey v.proto) (QuicSpec.retryNonce v.proto)
      (QuicSpec.retryPseudoPacket original (QuicSpec.retryWithoutTag v.proto unused dcid scid tok)) []
  retryTagSize _ _ _ _ _ _ := retry_tag_length _ _ _
  retryTagAead _ _ _ _ _ _ := rfl
  issueToken := token
  tokenClaims := claimsOf
  resetPrefix _ n := List.replicate n 0
  tokenKind t := (claimsOf t).map TokenClaims.kind
  emptyTokenKind := by simp [claimsOf_nil]
  issuedNonempty _ _ := by simp [token, unary]
  tokenKindCorrect _ _ h := by simp [h]
  equalToken a b := decide (a = b)
  issuedClaims := claimsOf_token
  tokenUnique _ _ _ _ e := token_inj e
  resetSize _ := by simp [pad16]
  idSpace := 2 ^ 64
  idsDistinct _ _ ha hb e := be8_inj ha hb e
  tokensDistinct a b ha hb e := by
    simp only [pad16_be8] at e
    exact be8_inj ha hb (List.append_cancel_right e)
  prefixSize _ _ := by simp
  equalCorrect _ _ := by simp
  equalTokenCost _ tail := tail.length
  equalBlind _ _ _ _ := rfl
  flowLabel _ _ := 1
  flowLabelSize _ _ := by decide
  flowLabelNonzero _ _ := by decide

/-- The source gives different IDs and tokens at indices 0 and 1. -/
example : source.connectionId 0 ≠ source.connectionId 1 ∧
    source.resetToken (source.connectionId 0) ≠ source.resetToken (source.connectionId 1) :=
  restart_fresh (crypto := source) (show 0 < 2 ^ 64 by decide) (show 1 < 2 ^ 64 by decide) (by decide)

/-- Failure case of the contract: a source that gives one fixed ID meets no
`idsDistinct` with an `idSpace` of two or more, and the same holds for its
tokens. -/
theorem constant_source_fails :
    ¬ (∀ a b : Nat, a < 2 → b < 2 → (fun _ : Nat => be8 7) a = (fun _ : Nat => be8 7) b → a = b) ∧
    ¬ (∀ a b : Nat, a < 2 → b < 2 →
      pad16 ((fun _ : Nat => be8 7) a) = pad16 ((fun _ : Nat => be8 7) b) → a = b) :=
  ⟨fun h => absurd (h 0 1 (by decide) (by decide) rfl) (by decide),
    fun h => absurd (h 0 1 (by decide) (by decide) rfl) (by decide)⟩

/-- Witness 5: at the counter `idSpace` the source is exhausted, and no
operation issues an ID. -/
theorem exhausted (port : ConnectionPort) (s : State) (full : s.next = source.idSpace) :
    (¬ ∃ b rpt output after, Operation source port s (.issueId b rpt) output after) ∧
      ¬ ∃ b output after, Operation source port s (.issuePreferred b) output after :=
  ⟨exhausted_no_issue full.ge, exhausted_no_preferred full.ge⟩

#print axioms source
#print axioms exhausted
#print axioms constant_source_fails


/-! ## Witness 2: a client binding issues two IDs

From `initialState` with 8-byte local IDs, a client opens a connection (ID
`be8 0`), takes the server's Initial (the counter moves to 2), processes it,
checks the server's parameters, and issues two more IDs. They are the source's
outputs at indices 2 and 3, and `fresh_never_repeats` shows the three IDs of
the run and their reset tokens are pairwise different. -/

/-- A client configuration: 8-byte IDs, room for four of them. -/
def issueConfig : Config :=
  { capacity := 4, listening := false, localIdLength := 8, zeroIds := false, multiplexed := false,
    admissionLifetime := 1, retryLifetime := 1, tokenLifetime := 1, resetBudget := 0,
    canSetFlowLabel := false, tokenCapacity := 0, replayCapacity := 0, localIdLimit := 4,
    pathMemory := 2 }

theorem issueConfig_valid : ConfigValid issueConfig := by
  simp [ConfigValid, issueConfig]

def la : Peer := ⟨[192, 0, 2, 2], 5000⟩
def ra : Peer := ⟨[192, 0, 2, 1], 443⟩

/-- The server's Source Connection ID. -/
def serverId : Bytes := be8 99

/-- The server's Initial, addressed to the client's ID. -/
def serverInitial : Packet := .initial .v1 0 (be8 0) serverId [] 1 0 []

def answer : Datagram := ⟨⟨la, ra⟩, [], .known serverInitial, []⟩

/-- RFC 9000 7.3, 18.2: the server's authenticated IDs. -/
def serverIds : TransportIds :=
  { originalDestination := some (be8 0), initialSource := some serverId, retrySource := none,
    statelessReset := none, preferredAddress := none, preferredResetToken := none }

/-- A connection port whose codec returns the server's Initial, whose packets
decrypt to no frames, and whose TLS reports `serverIds` with an active ID
limit of four. -/
def issuePort : ConnectionPort where
  decode _ _ := (.known serverInitial, [])
  payload _ := some []
  resetOwner _ := 0
  preferredPaths _ := []
  idleExpired _ := False
  currentPto _ := 1000
  currentPtoPositive _ := by decide
  peerClosed _ := False
  pathValidated _ _ := False
  retirementAcknowledged _ _ := False
  clientVersions _ := none
  parameters _ := some (serverIds, .missing, 4)

def i0 : State := initialState 0 issueConfig exampleSelection [] [] false 0 0 0

def b0 : Binding := binding i0 0 la ra [] true .v1 (be8 0) (be8 0) (be8 0) [] none false 1000

def i1 : State :=
  { i0 with
    connections := i0.connections ++ [b0],
    next := i0.next + 1,
    cache := if i0.clientTokensFull ||
        decide (i0.config.tokenCapacity < (i0.clientUsedTokens ++
          (none : Option CachedToken).toList.map CachedToken.value).length) then [] else
      i0.cache.filter (fun t => match (none : Option CachedToken) with
        | some selected => t.value != selected.value | none => true),
    clientTokensFull := i0.clientTokensFull ||
      decide (i0.config.tokenCapacity < (i0.clientUsedTokens ++
        (none : Option CachedToken).toList.map CachedToken.value).length),
    clientUsedTokens := rememberTokens i0.config.tokenCapacity
      (i0.clientUsedTokens ++ ((none : Option CachedToken).toList.map CachedToken.value)),
    notices := i0.notices ++ [.opened i0.next] }

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- Evaluates premises on this section's states. -/
macro "isimp" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp [i0, b0, i1,
  initialState, binding, issueConfig, issuePort, source, be8, la, ra, serverId, serverInitial,
  answer, serverIds, room, Fresh, rememberTokens, activeIds, live, owns, matched, unrouted,
  noReset, resetHit, Packet.dcid, Packet.scid, Packet.version?, Packet.isInitial,
  Packet.protected, Datagram.packets, Datagram.routedPackets, Header.dcid, acceptable,
  VersionAccept, Binding.note, Binding.noteLedger, ledgerCapacity, replace] $[$loc]?)

theorem open0 : Operation source issuePort i0 (.open la ra [] .v1 none 1000) .consumed i1 :=
  Operation.open i0 la ra [] .v1 none 1000 (be8 0) (be8 0)
    (by isimp) (by isimp) (by isimp) (by isimp) rfl (by isimp) (by isimp) (by isimp)
    (by decide) rfl b0 rfl

theorem i0_reachable : Reachable source issuePort i0 :=
  .start 0 issueConfig exampleSelection [] [] false 0 0 0 issueConfig_valid (by simp)

/-- The binding after the answer is counted for its address. -/
def b0' : Binding := b0.note (ledgerCapacity issueConfig) ra 0 0

def i1' : State := { i1 with connections := [b0'] }

theorem decoded : Decoded issuePort answer := rfl

theorem accounted : beforeInput issuePort i1 (.datagram answer) = i1' := by
  have m : matched i1 answer b0 := by isimp
  have known : ∃ p, answer.header = .known p := ⟨_, rfl⟩
  have conn : i1.connections = [b0] := by isimp
  have sock : i1.socketOpen = true := by isimp
  simp only [beforeInput, decoded, sock, and_self, ↓reduceIte]
  unfold account
  rw [conn, List.map_cons, List.map_nil]
  simp only [m, known, and_self, ↓reduceIte]
  rfl

def r1 : Receipt := ⟨i1'.next, answer, [serverInitial]⟩

def b1 : Binding := { b0' with inflight := some r1 }

def i2 : State :=
  { (replace i1' b1) with next := i1'.next + 1, notices := i1'.notices ++ [.receive b0'.conn r1] }

theorem receive1 : Step source issuePort i1 (.datagram answer) .consumed i2 := by
  refine .perform (by isimp) (fun d e => by cases e; exact decoded) ?_
  rw [accounted]
  exact Operation.receive i1' b0' answer [serverInitial]
    (by simp [i1', b0']; isimp) (by simp [i1', b0']; isimp) (by simp [b0']; isimp)
    (by simp [b0']; isimp) (by simp [b0']; isimp) (by isimp) r1 rfl


/-- The packets the client processes. -/
def pk : List Packet := [serverInitial]

/-- The first Initial among the processed packets. -/
def fi : Option Packet := pk.find? Packet.isInitial

/-- RFC 9000 7.2: the client takes the server's Source Connection ID. -/
def remote1 : Bytes :=
  if b1.client && !b1.authenticated then fi.map Packet.scid |>.getD b1.peerInitial else b1.peerInitial

def route1 : Route :=
  ⟨r1.datagram.path, remote1,
    b1.client || pk.any (fun p => match p with | .handshake .. => true | _ => false)⟩

def b2 : Binding :=
  { b1 with
    inflight := none,
    authenticatedPaths := if pk.isEmpty then b1.authenticatedPaths else
      recent i2.config.pathMemory
        (b1.authenticatedPaths.filter (fun seen =>
            seen != (r1.datagram.path, r1.datagram.header.dcid)) ++
          [(r1.datagram.path, r1.datagram.header.dcid)]),
    pendingFrames := b1.pendingFrames ++ pk.flatMap (fun p =>
      (issuePort.payload p |>.getD []).filterMap (fun frame => match frame with
        | .newConnectionId .. | .retireConnectionId .. | .newToken .. => some (p, frame)
        | _ => none)),
    originalInitialKeys := b1.originalInitialKeys &&
      !(pk.any (fun p => match p with
        | .handshake v .. => v == b1.version | _ => false)),
    authenticated := b1.authenticated || !pk.isEmpty,
    peerInitial := remote1,
    peerIds := if b1.client && !b1.authenticated && !pk.isEmpty then
      [⟨0, remote1, none, false⟩] else b1.peerIds,
    routes := if b1.client && !b1.authenticated && !pk.isEmpty then
      [route1] else b1.routes.map (fun route =>
        if route.path = r1.datagram.path &&
          pk.any (fun p => match p with | .handshake .. => true | _ => false) then
          { route with validated := true } else route) }

def i3 : State := replace i2 b2

macro "jsimp" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp [i0, b0, i1, b0', i1',
  r1, b1, i2, pk, fi, remote1, route1, b2, i3,
  initialState, binding, issueConfig, issuePort, source, be8, la, ra, serverId, serverInitial,
  answer, serverIds, room, Fresh, rememberTokens, activeIds, live, owns, matched, unrouted,
  noReset, resetHit, Packet.dcid, Packet.scid, Packet.version?, Packet.isInitial,
  Packet.protected, Datagram.packets, Datagram.routedPackets, Header.dcid, acceptable,
  VersionAccept, Binding.note, Binding.noteLedger, ledgerCapacity, replace, ResultOrder,
  IdsValid, IdError, VersionInfoValid, VersionInfoError, effectiveVersionInfo] $[$loc]?)

/-- RFC 9000 12.2: one packet, in its order. -/
theorem single_order : ResultOrder b1 r1 pk := by
  refine ⟨by simp [r1, pk], ?_⟩
  intro first before after e _ _ p mem
  have lengths := congrArg List.length e
  simp only [pk, List.length_cons, List.length_nil, List.length_append] at lengths
  have empty : after = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst empty
  cases mem

theorem processed1 : Operation source issuePort i2 (.processed 0 r1.number pk) .consumed i3 :=
  Operation.processed (port := issuePort) i2 b1 r1 pk (by jsimp) (by jsimp) (by jsimp)
    single_order (by simp [pk, issuePort]) (by jsimp) (by simp [pk, b1, b0', b0, binding, serverInitial, Packet.isInitial])
    (by simp [pk]) fi rfl remote1 rfl route1 rfl

def b3 : Binding :=
  { b2 with
    parametersChecked := true, peerLimit := 4, pto := 1000,
    peerIds := b2.peerIds.map (fun i => if i.sequence = 0 then
      { i with token := serverIds.statelessReset } else i) ++
        (if b2.client then serverIds.preferredAddress.toList.map
          (fun id => ⟨1, id, serverIds.preferredResetToken, false⟩) else []) }

def i4 : State :=
  { (replace i3 b3) with
    notices := i3.notices ++ (if b2.initialId.isEmpty then [] else [.needConnectionId b2.conn]) }

theorem parameters2 :
    Operation source issuePort i3 (.peerParameters 0 serverIds .missing 4 1000) .consumed i4 :=
  Operation.parameters i3 b2 serverIds .missing 4 1000 (by jsimp) (by jsimp) (by jsimp)
    (by jsimp) (by jsimp) (by jsimp) (by jsimp) (by jsimp) (by jsimp)

/-- RFC 9000 5.1.1: the first new ID, sequence 1. -/
noncomputable def ls1 : LocalId := ⟨b3.localNext, be8 2, false⟩

noncomputable def b4 : Binding :=
  { b3 with
    localIds := b3.localIds ++ [ls1]
    localNext := b3.localNext + 1
    retirePriorTo := 0
    supplyNeeded := false }

noncomputable def a5 : State := replace i4 b4

noncomputable def i5 : State :=
  { a5 with
    next := i4.next + 1,
    notices := a5.notices ++ [.newConnectionId b3.conn ls1.sequence 0 (be8 2) (source.resetToken (be8 2))] }

/-- The second new ID, sequence 2. -/
noncomputable def ls2 : LocalId := ⟨b4.localNext, be8 3, false⟩

noncomputable def b5 : Binding :=
  { b4 with
    localIds := b4.localIds ++ [ls2]
    localNext := b4.localNext + 1
    retirePriorTo := 0
    supplyNeeded := false }

noncomputable def a6 : State := replace i5 b5

noncomputable def i6 : State :=
  { a6 with
    next := i5.next + 1,
    notices := a6.notices ++ [.newConnectionId b4.conn ls2.sequence 0 (be8 3) (source.resetToken (be8 3))] }

macro "ksimp" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp [i0, b0, i1, b0', i1',
  r1, b1, i2, pk, fi, remote1, route1, b2, i3, b3, i4, ls1, b4, a5, i5, ls2, b5, a6, i6, NoticeIssues,
  initialState, binding, issueConfig, issuePort, source, be8, la, ra, serverId, serverInitial,
  answer, serverIds, Packet.scid, Packet.isInitial, Binding.note, Binding.noteLedger,
  ledgerCapacity, replace] $[$loc]?)

theorem issue3 : Operation source issuePort i4 (.issueId 0 0) .consumed i5 :=
  Operation.issueId i4 b3 0 (be8 2) (by ksimp) (by ksimp) (by ksimp) (by ksimp) (by ksimp)
    (by ksimp) (by ksimp) (by ksimp) (by ksimp) (by ksimp) (by ksimp) (by ksimp) (by ksimp)
    (by ksimp) ls1 rfl a5 rfl

theorem issue4 : Operation source issuePort i5 (.issueId 0 0) .consumed i6 :=
  Operation.issueId i5 b4 0 (be8 3) (by ksimp) (by ksimp) (by ksimp) (by ksimp) (by ksimp)
    (by ksimp) (by ksimp) (by ksimp) (by ksimp) (by ksimp) (by ksimp) (by ksimp) (by ksimp)
    (by ksimp) ls2 rfl a6 rfl

theorem step0 : Step source issuePort i0 (.open la ra [] .v1 none 1000) .consumed i1 :=
  .perform (by ksimp) (fun _ e => by cases e) open0

theorem step2 : Step source issuePort i2 (.processed 0 r1.number pk) .consumed i3 :=
  .perform (by ksimp) (fun _ e => by cases e) processed1

theorem step3 : Step source issuePort i3 (.peerParameters 0 serverIds .missing 4 1000) .consumed i4 :=
  .perform (by ksimp) (fun _ e => by cases e) parameters2

theorem step4 : Step source issuePort i4 (.issueId 0 0) .consumed i5 :=
  .perform (by ksimp) (fun _ e => by cases e) issue3

theorem step5 : Step source issuePort i5 (.issueId 0 0) .consumed i6 :=
  .perform (by ksimp) (fun _ e => by cases e) issue4

/-- The run issues `be8 0` (the opened connection's ID), then nothing while it
receives, processes and checks parameters, then `be8 2` and `be8 3`. -/
theorem issueRun : IssueRun source issuePort i0 [be8 0, be8 2, be8 3] i6 := by
  refine .issue step0 ⟨by ksimp, .opened 0, by ksimp, by ksimp⟩ ?_
  refine .quiet receive1 (fun id ⟨_, n, mem, issues⟩ => ?_) ?_
  · have tail : i2.notices.drop i1.notices.length = [.receive 0 r1] := by ksimp
    rw [tail] at mem
    simp only [List.mem_singleton] at mem
    subst mem
    exact issues
  refine .quiet step2 (fun id ⟨_, n, mem, _⟩ => ?_) ?_
  · have same : i3.notices.drop i2.notices.length = [] := by ksimp
    rw [same] at mem
    cases mem
  refine .quiet step3 (fun id ⟨_, n, mem, issues⟩ => ?_) ?_
  · have tail : i4.notices.drop i3.notices.length = [.needConnectionId 0] := by ksimp
    rw [tail] at mem
    simp only [List.mem_singleton] at mem
    subst mem
    exact issues
  refine .issue step4 ⟨by ksimp, .newConnectionId 0 1 0 (be8 2) (source.resetToken (be8 2)),
    by ksimp, rfl⟩ ?_
  exact .issue step5 ⟨by ksimp, .newConnectionId 0 2 0 (be8 3) (source.resetToken (be8 3)),
    by ksimp, rfl⟩ (.nil _)

/-- Witness 2 (RFC 9000 5.1, 10.3.2): the two IDs the binding issued, and their
reset tokens, differ, by `fresh_never_repeats` on the run from a reachable
start. -/
theorem two_issues :
    be8 2 ≠ be8 3 ∧ source.resetToken (be8 2) ≠ source.resetToken (be8 3) := by
  obtain ⟨ids, tokens⟩ := fresh_never_repeats i0_reachable issueRun
  have later := (List.nodup_cons.mp (List.nodup_cons.mp ids).2).1
  simp only [List.map_cons, List.map_nil] at tokens
  have laterToken := (List.nodup_cons.mp (List.nodup_cons.mp tokens).2).1
  exact ⟨fun e => later (by simp [e]), fun e => laterToken (by simp [e])⟩

#print axioms issueRun
#print axioms two_issues

end QuicEndpointSpec.IssueWitness
