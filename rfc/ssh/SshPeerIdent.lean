import SshSatisfiableServer

/-! # RFC 4253 §4.2: the identification a party reads is the one its peer sent

A party reads the bytes its peer wrote, in order, over "any 8-bit clean,
binary-transparent transport" (RFC 4253 §4). At any moment it has read some
prefix of them. Here: when the peer's bytes start with a greeting its
sender rules allow (`GreetingSendValid`), the identification the reader takes
from any prefix (`recvClientIdent`, `recvServerIdent`) is the peer's, and the
bytes the reader keeps for binary packets are a prefix of the peer's binary
packets.

* `recvClientIdent_prefix`: a server reading a client's greeting reads the
  client's identification, or needs more bytes (`IdentError.incomplete`).
* `recvServerIdent_prefix`: a client reading a server's greeting, with any
  lines before the identification (§4.2: "The server MAY send other lines of
  data before sending the version string"), reads the server's
  identification, with one exception the RFC leaves open (`cr_comment`).
* `peerIdent_of_prefix`: on two connections that meet `ConnOk`, the side
  whose received bytes are a prefix of what the other side sent either has
  read no binary packet or records the other side's identification as its
  peer's (V_C or V_S of the exchange hash, §8).
* `witness_peerIdent`: the premise can hold with packets read: the client
  and the server of `SshSatisfiable` and `SshSatisfiableServer` each read what
  the other sent, and each records the other's identification.

The exception. §5.1 lets a compatibility server send its identification line
without CR ("the server SHOULD NOT send the Carriage Return character"), and
§4.2 lets the comments hold any character but null (and LF ends the line).
A comments field that ends in CR, sent without the CR of the line end, reads
as a line ending in CR LF: the client reads the comments without their last
CR. `cr_comment` exhibits it. The RFC does not settle it; no rule of the
spec is changed. -/

namespace Ssh
namespace PeerIdent

open WireProps

/-! ## Prefixes -/

/-- A prefix of `a ++ b` is shorter than `a` and a prefix of it, or is `a`
followed by a prefix of `b`. -/
theorem prefix_append_cases {s a b : Bytes} (h : s <+: a ++ b) :
    (s.length < a.length ∧ s <+: a) ∨ ∃ r, s = a ++ r ∧ r <+: b := by
  have hs : s = (a ++ b).take s.length := List.prefix_iff_eq_take.mp h
  by_cases hl : s.length < a.length
  · left
    refine ⟨hl, ?_⟩
    rw [hs, List.take_append_of_le_length (by omega)]
    exact List.take_prefix _ _
  · right
    rw [List.take_append, List.take_of_length_le (by omega)] at hs
    exact ⟨_, hs, List.take_prefix _ _⟩

theorem splitLine_none {s : Bytes} (h : (10 : UInt8) ∉ s) : splitLine s = none := by
  induction s with
  | nil => rfl
  | cons b r ih =>
    simp only [List.mem_cons, not_or] at h
    simp only [splitLine, Ne.symm h.1, ite_false, ih h.2]

/-- Reading the first line of a prefix of `L LF Y`, where `L` has no LF:
either the LF has not arrived, or the line is `L` and the rest is a prefix
of `Y`. -/
theorem splitLine_prefix {L Y s : Bytes} (h10 : (10 : UInt8) ∉ L) (hp : s <+: L ++ 10 :: Y) :
    (s.length ≤ L.length ∧ splitLine s = none) ∨
      ∃ r, s = L ++ 10 :: r ∧ splitLine s = some (L, r) ∧ r <+: Y := by
  rw [show L ++ 10 :: Y = (L ++ [10]) ++ Y by simp] at hp
  rcases prefix_append_cases hp with ⟨hl, hpre⟩ | ⟨r, rfl, hr⟩
  · left
    have hpre' : s <+: L :=
      List.prefix_of_prefix_length_le hpre (List.prefix_append L [10]) (by simp at hl; omega)
    exact ⟨hpre'.length_le, splitLine_none fun h => h10 (hpre'.subset h)⟩
  · right
    refine ⟨r, by simp, ?_, hr⟩
    rw [show L ++ [10] ++ r = L ++ 10 :: r by simp]
    exact splitLine_append L r h10

theorem startsWithSSH_prefix {s x : Bytes} (hp : s <+: x) (h : startsWithSSH s = true) :
    startsWithSSH x = true := by
  simp only [startsWithSSH, beq_iff_eq] at h ⊢
  have h4 : 4 ≤ s.length := by
    have := congrArg List.length h
    simp [nm] at this
    omega
  obtain ⟨u, rfl⟩ := hp
  rw [List.take_append_of_le_length h4]
  exact h

/-- A line that does not begin with "SSH-", ended by CR or LF, does not begin
a stream with "SSH-", whatever follows. -/
theorem line_not_SSH {l : Bytes} (t0 : UInt8) (ht : t0 = 13 ∨ t0 = 10) (hl : ¬ startsWithSSH l = true)
    (y : Bytes) : ¬ startsWithSSH (l ++ t0 :: y) = true := by
  simp only [startsWithSSH, beq_iff_eq] at hl ⊢
  intro heq
  by_cases hlen : 4 ≤ l.length
  · rw [List.take_append_of_le_length hlen] at heq
    exact hl heq
  · have h1 : (nm "SSH-")[l.length]? = some t0 := by
      rw [← heq, List.getElem?_take_of_lt (by omega), List.getElem?_append_right le_rfl]
      simp
    generalize l.length = k at h1 hlen
    rcases k with _ | _ | _ | _ | k
    all_goals first
      | omega
      | (rcases ht with rfl | rfl <;> exact absurd h1 (by decide))

/-! ## A server reads a client's greeting -/

/-- RFC 4253 §4.2 at a server: from any prefix of what a client sent (its
identification line, then its binary packets), the server reads the
client's identification, with the rest a prefix of the client's binary
packets, or needs more bytes. -/
theorem recvClientIdent_prefix (mode : IdentMode) {i : Ident} (hv : i.SendValid) {wire rb : Bytes}
    (hp : rb <+: identLine i ++ wire) :
    (∃ rest, recvClientIdent mode rb = .ok (i, rest) ∧ rest <+: wire) ∨
      recvClientIdent mode rb = .error .incomplete := by
  have hnl := (identBody_noLF i hv).1
  have h13 : (10 : UInt8) ∉ identBody i ++ [13] := by
    simp only [List.mem_append, List.mem_singleton, not_or]
    exact ⟨hnl, by decide⟩
  rw [show identLine i ++ wire = (identBody i ++ [13]) ++ 10 :: wire by simp [identLine]] at hp
  rcases splitLine_prefix h13 hp with ⟨hl, hnone⟩ | ⟨r, rfl, -, hr⟩
  · right
    have hlen := hv.2.2.2
    have h255 : rb.length < 255 := by
      simp only [identLine, List.length_append, List.length_cons, List.length_nil] at hlen hl
      omega
    unfold recvClientIdent takeIdentLine
    rw [hnone, ite_neg' (by omega)]
  · left
    refine ⟨r, ?_, hr⟩
    rw [show identBody i ++ [13] ++ 10 :: r = identLine i ++ r by simp [identLine]]
    exact recvClientIdent_identLine mode i r hv

/-! ## A client reads a server's greeting -/

/-- What `stripCR` leaves of an identification body sent without its CR:
the body, or the body without a last CR, which ends the comments. -/
theorem body_last_cr {i : Ident} (hs : i.software.all versionChar = true)
    (h : (identBody i).getLast? = some 13) :
    ∃ c, i.comments = some (c ++ [13]) ∧ (identBody i).dropLast = identBody { i with comments := some c } := by
  have hsw : ∀ b ∈ i.software, b ≠ 13 := fun b hb =>
    (versionChar_ne b (List.all_eq_true.mp hs b hb)).2.2.2.2
  obtain ⟨p, sw, cm⟩ := i
  simp only at hsw
  cases cm with
  | none =>
    exfalso
    simp only [identBody, List.append_nil] at h
    rcases List.eq_nil_or_concat sw with rfl | ⟨sw', x, rfl⟩
    · simp at h
    · simp only [List.append_assoc, List.getLast?_append, List.getLast?_singleton] at h
      simp at h
      exact hsw x (by simp) h
  | some c =>
    rcases List.eq_nil_or_concat c with rfl | ⟨c', x, rfl⟩
    · have e : identBody ⟨p, sw, some []⟩ = (nm "SSH-" ++ p ++ [45] ++ sw) ++ [32] := by simp [identBody]
      rw [e, List.getLast?_append] at h
      simp at h
    · simp only [identBody, List.getLast?_append, List.getLast?_cons] at h
      simp at h
      subst h
      refine ⟨c', by simp, ?_⟩
      have e : identBody ⟨p, sw, some (c' ++ [13])⟩ = identBody ⟨p, sw, some c'⟩ ++ [13] := by
        simp [identBody]
      simp only [List.concat_eq_append]
      rw [e, List.dropLast_concat]

/-- The reader's result on a stream that starts with "SSH-" and whose first
line is `L`: the line with its CR stripped parses to the identification read,
and the rest of the stream is what follows the line. -/
theorem recvServerIdentAux_line (mode : IdentMode) (fuel : Nat) {L r : Bytes}
    (hst : startsWithSSH (L ++ 10 :: r) = true) (hsplit : splitLine (L ++ 10 :: r) = some (L, r))
    {ls : List Bytes} {i' : Ident} {rest : Bytes}
    (h : recvServerIdentAux mode (fuel + 1) (L ++ 10 :: r) = .ok (ls, i', rest)) :
    ∃ body, stripCR mode L = .ok body ∧ parseIdentBody clientAccepts body = .ok i' ∧ rest = r := by
  unfold recvServerIdentAux at h
  rw [ite_pos' hst] at h
  unfold takeIdentLine at h
  rw [hsplit] at h
  dsimp only at h
  by_cases hlen : L.length + 1 > 255
  · rw [ite_pos' hlen] at h; cases h
  · rw [ite_neg' hlen] at h
    cases hs : stripCR mode L with
    | error e => rw [hs] at h; cases h
    | ok body =>
      rw [hs] at h
      dsimp only at h
      cases hp : parseIdentBody clientAccepts body with
      | error e => rw [hp] at h; cases h
      | ok i =>
        rw [hp] at h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, rfl⟩ := h
        exact ⟨body, rfl, hp, rfl⟩

/-- The reading of a server's lines and identification, by induction on the
lines before the identification line. -/
theorem recvServerIdentAux_prefix (mode : IdentMode) {i : Ident}
    (hp : i.proto = nm "2.0" ∨ i.proto = nm "1.99") (hs : i.software.all versionChar = true)
    (hc : ∀ c, i.comments = some c → ¬ c.contains 0 ∧ ¬ c.contains 10) (crlf : Bool) (wire : Bytes) :
    ∀ (pre : List (Bytes × Bool)), (∀ l ∈ pre, ¬ startsWithSSH l.1 ∧ ¬ l.1.contains 10) →
    ∀ fuel s ls i' rest,
      s <+: (pre.map (fun x => x.1 ++ (if x.2 then [13, 10] else [10]))).flatten ++
        (identBody i ++ (if crlf then [13, 10] else [10])) ++ wire →
      recvServerIdentAux mode fuel s = .ok (ls, i', rest) →
      (i' = i ∨ (crlf = false ∧ ∃ c, i.comments = some (c ++ [13]) ∧ i' = { i with comments := some c })) ∧
        rest <+: wire := by
  have hacc : i.proto ∈ clientAccepts := by rcases hp with h | h <;> simp [h, clientAccepts]
  obtain ⟨hstartB, hn10, -, hparse⟩ := identBody_reads clientAccepts i hp hacc hs hc
  intro pre
  induction pre with
  | nil =>
    intro _ fuel s ls i' rest hpre hrd
    simp only [List.map_nil, List.flatten_nil, List.nil_append] at hpre
    rcases fuel with _ | fuel
    · simp [recvServerIdentAux] at hrd
    have hL : (10 : UInt8) ∉ identBody i ++ (if crlf then [13] else []) := by
      cases crlf <;> simp [hn10]
    rw [show identBody i ++ (if crlf then [13, 10] else [10]) ++ wire =
        (identBody i ++ (if crlf then [13] else [])) ++ 10 :: wire by cases crlf <;> simp] at hpre
    rcases splitLine_prefix hL hpre with ⟨-, hnone⟩ | ⟨r, rfl, hsplit, hr⟩
    · unfold recvServerIdentAux at hrd
      split at hrd
      · unfold takeIdentLine at hrd
        rw [hnone] at hrd
        dsimp only at hrd
        by_cases h255 : 255 ≤ s.length <;> simp [h255] at hrd
      · rw [hnone] at hrd; dsimp only at hrd; cases hrd
    · have hst : startsWithSSH ((identBody i ++ if crlf = true then [13] else []) ++ 10 :: r) = true := by
        rw [List.append_assoc]; exact hstartB _
      obtain ⟨body, hstrip, hpb, rfl⟩ := recvServerIdentAux_line mode fuel hst hsplit hrd
      refine ⟨?_, hr⟩
      cases crlf with
      | true =>
        simp [stripCR] at hstrip
        subst hstrip
        rw [hparse] at hpb
        exact Or.inl (Except.ok.inj hpb).symm
      | false =>
        simp only [Bool.false_eq_true, ite_false, List.append_nil] at hstrip
        unfold stripCR at hstrip
        split at hstrip
        · rename_i hlast
          obtain ⟨c, hcm, hdrop⟩ := body_last_cr hs hlast
          have hc' : ∀ c', ({ i with comments := some c } : Ident).comments = some c' →
              ¬ c'.contains 0 ∧ ¬ c'.contains 10 := by
            intro c' hc'
            simp only [Option.some.injEq] at hc'
            subst hc'
            obtain ⟨h0, h10⟩ := hc _ hcm
            exact ⟨fun h => h0 (by simp at h ⊢; exact h), fun h => h10 (by simp at h ⊢; exact h)⟩
          obtain ⟨-, -, -, hparse'⟩ := identBody_reads clientAccepts { i with comments := some c } hp hacc hs hc'
          rw [← Except.ok.inj hstrip, hdrop, hparse'] at hpb
          exact Or.inr ⟨rfl, c, hcm, (Except.ok.inj hpb).symm⟩
        · split at hstrip
          · rw [← Except.ok.inj hstrip, hparse] at hpb
            exact Or.inl (Except.ok.inj hpb).symm
          · cases hstrip
  | cons x pre ih =>
    intro hpre fuel s ls i' rest hp' hrd
    obtain ⟨l, cr⟩ := x
    obtain ⟨hl1, hl2⟩ := hpre (l, cr) List.mem_cons_self
    have hl10 : (10 : UInt8) ∉ l := fun h => hl2 (List.contains_iff_mem.mpr h)
    rcases fuel with _ | fuel
    · simp [recvServerIdentAux] at hrd
    generalize hY : (pre.map (fun x => x.1 ++ (if x.2 then [13, 10] else [10]))).flatten ++
      (identBody i ++ (if crlf then [13, 10] else [10])) ++ wire = Y at hp'
    have hp2 : s <+: (l ++ (if cr then [13] else [])) ++ 10 :: Y := by
      rw [← hY]
      simp only [List.map_cons, List.flatten_cons] at hp'
      cases cr <;> simpa using hp'
    have hnot : ¬ startsWithSSH s = true := by
      intro h
      have := startsWithSSH_prefix hp2 h
      cases cr
      · simp only [Bool.false_eq_true, ite_false, List.append_nil] at this
        exact line_not_SSH 10 (Or.inr rfl) hl1 Y this
      · simp only [ite_true, List.append_assoc, List.singleton_append] at this
        exact line_not_SSH 13 (Or.inl rfl) hl1 _ this
    have hL : (10 : UInt8) ∉ l ++ (if cr then [13] else []) := by
      cases cr <;> simp [hl10]
    simp only [recvServerIdentAux, hnot, Bool.false_eq_true, ite_false] at hrd
    rcases splitLine_prefix hL hp2 with ⟨-, hnone⟩ | ⟨r, -, hsplit, hr⟩
    · simp [hnone] at hrd
    · simp only [hsplit] at hrd
      split at hrd
      · rename_i ls' i'' r'' hrec
        simp only [Except.ok.injEq, Prod.mk.injEq] at hrd
        obtain ⟨-, rfl, rfl⟩ := hrd
        exact ih (fun y hy => hpre y (List.mem_cons_of_mem _ hy)) fuel r ls' i'' r'' (hY ▸ hr) hrec
      · cases hrd

/-- RFC 4253 §4.2 at a client: from any prefix of what a server sent (its
greeting, then its binary packets), an identification the client reads is
the server's, with the rest a prefix of the server's binary packets; or,
when the server sent its line without CR (§5.1) and its comments end in CR,
the server's identification without that CR. -/
theorem recvServerIdent_prefix (mode : IdentMode) {pre : List (Bytes × Bool)} {i : Ident}
    {greeting wire rb : Bytes} (hg : ServerGreetingSendValid pre i greeting) (hp : rb <+: greeting ++ wire)
    {ls : List Bytes} {i' : Ident} {rest : Bytes} (hrd : recvServerIdent mode rb = .ok (ls, i', rest)) :
    (i' = i ∨ ∃ c, i.comments = some (c ++ [13]) ∧ i' = { i with comments := some c }) ∧ rest <+: wire := by
  unfold recvServerIdent at hrd
  rcases hg with ⟨⟨hpv, hs, hc, -⟩, hpre, rfl⟩ | ⟨hpv, hs, hc, rfl, hw, -⟩
  · have := recvServerIdentAux_prefix mode (Or.inl hpv) hs hc true wire pre hpre _ rb ls i' rest
      (by simpa [identLine, List.append_assoc] using hp) hrd
    obtain ⟨h1, h2⟩ := this
    exact ⟨h1.elim Or.inl (fun h => absurd h.1 (by decide)), h2⟩
  · have hpre : ∀ l ∈ ([] : List (Bytes × Bool)), ¬ startsWithSSH l.1 ∧ ¬ l.1.contains 10 := by simp
    rcases hw with rfl | rfl
    · obtain ⟨h1, h2⟩ := recvServerIdentAux_prefix mode (Or.inr hpv) hs hc true wire [] hpre _ rb ls i' rest
        (by simpa [identLine] using hp) hrd
      exact ⟨h1.elim Or.inl (fun h => absurd h.1 (by decide)), h2⟩
    · obtain ⟨h1, h2⟩ := recvServerIdentAux_prefix mode (Or.inr hpv) hs hc false wire [] hpre _ rb ls i' rest
        (by simpa using hp) hrd
      exact ⟨h1.elim Or.inl (fun h => Or.inr h.2), h2⟩

/-- The exception is real: a compatibility server's line "SSH-1.99-x y CR"
ended by LF alone, which its sender rules allow, reads at the client as the
identification with comments "y". -/
theorem cr_comment (mode : IdentMode) :
    let i : Ident := ⟨nm "1.99", nm "x", some (nm "y" ++ [13])⟩
    ServerGreetingSendValid [] i (identBody i ++ [10]) ∧
    recvServerIdent mode (identBody i ++ [10]) = .ok ([], { i with comments := some (nm "y") }, []) := by
  refine ⟨Or.inr ⟨rfl, by decide, ?_, rfl, Or.inr rfl, by decide⟩, ?_⟩
  · intro c hc
    simp only [Option.some.injEq] at hc
    subst hc
    decide
  · cases mode <;> decide

/-! ## On two connections -/

/-- On two connections that meet `ConnOk`, where `b`'s received bytes are a
prefix of what `a` sent and `b` is the other side: either `b` has read no
binary packet, or `b` records `a`'s identification line as its peer's, with
the one exception of `recvServerIdent_prefix` (a server line sent without CR
whose comments end in CR). -/
theorem peerIdent_of_prefix {Ea Eb : Env} {ca cb : Conn} {sba rba sbb rbb : Bytes}
    (ha : ConnOk Ea ca sba rba) (hb : ConnOk Eb cb sbb rbb) (hside : cb.side ≠ ca.side)
    (hp : rbb <+: sba) :
    cb.recvPayloads = [] ∨ cb.peerIdent = ca.ownIdent ∨
      (∃ c, ca.ownIdent.comments = some (c ++ [13]) ∧
        cb.peerIdent = { ca.ownIdent with comments := some c }) := by
  obtain ⟨ga, wa, -, rfl, hga, -⟩ := ha
  obtain ⟨gb, wb, rwb, -, -, hpi, hnil, -⟩ := hb
  cases hcb : cb.side <;> cases hca : ca.side <;> rw [hcb, hca] at hside <;> try exact absurd rfl hside
  · -- b is the client, a the server
    rw [hcb] at hpi
    rw [hca] at hga
    obtain ⟨pre, hg⟩ := hga
    simp only [PeerIdentOk] at hpi
    split at hpi
    · rename_i ls i rest hrd
      obtain ⟨hpe, -⟩ := hpi
      obtain ⟨h1, -⟩ := recvServerIdent_prefix Eb.identMode hg (by simpa using hp) hrd
      rw [hpe]
      exact Or.inr h1
    · exact Or.inl (hnil hpi)
  · -- b is the server, a the client
    rw [hcb] at hpi
    rw [hca] at hga
    obtain ⟨hv, rfl⟩ := hga
    simp only [PeerIdentOk] at hpi
    split at hpi
    · rename_i i rest hrd
      obtain ⟨hpe, -⟩ := hpi
      rw [hpe]
      rcases recvClientIdent_prefix Eb.identMode hv (wire := wa) (by simpa using hp) with
        ⟨r, hr, -⟩ | hr <;> rw [hr] at hrd
      · simp only [Except.ok.injEq, Prod.mk.injEq] at hrd
        exact Or.inr (Or.inl hrd.1.symm)
      · cases hrd
    · exact Or.inl (hnil hpi)

/-! ## The premise can hold -/

open Witness WitnessServer in
/-- The premise of `peerIdent_of_prefix` holds both ways for the witness
session of `SshSatisfiable` and `SshSatisfiableServer`: both connections meet
`ConnOk`, each side read exactly the bytes the other sent, and each has read
binary packets, so the theorem gives each side the other's identification
(its second case). -/
theorem witness_peerIdent :
    ConnOk (envC witnessPrims policy) (conn witnessPrims witnessSign) (sentBytes witnessPrims)
      (readBytes witnessPrims witnessSign) ∧
    ConnOk (envS witnessPrims) (sconn witnessPrims witnessSign) (readBytes witnessPrims witnessSign)
      (sentBytes witnessPrims) ∧
    (conn witnessPrims witnessSign).recvPayloads ≠ [] ∧ (sconn witnessPrims witnessSign).recvPayloads ≠ [] ∧
    (conn witnessPrims witnessSign).peerIdent = (sconn witnessPrims witnessSign).ownIdent ∧
    (sconn witnessPrims witnessSign).peerIdent = (conn witnessPrims witnessSign).ownIdent := by
  have hc := client_connOk witnessPrims witnessSign policy witnessPrims_ok
  have hs := server_connOk witnessPrims witnessSign witnessPrims_ok
  have hpc : (conn witnessPrims witnessSign).recvPayloads ≠ [] := by
    rw [← (ends_meet witnessPrims witnessSign).1]
    change (sentMsgs (srun witnessPrims witnessSign)).map encodeMsg ≠ []
    rw [sentMsgs_srun]; simp [recvList]
  have hps : (sconn witnessPrims witnessSign).recvPayloads ≠ [] := by
    rw [← (ends_meet witnessPrims witnessSign).2.1]
    change (sentMsgs (run witnessPrims witnessSign)).map encodeMsg ≠ []
    rw [sentMsgs_run]; simp [sentList]
  have h1 := peerIdent_of_prefix hs hc (by decide) (List.prefix_refl _)
  have h2 := peerIdent_of_prefix hc hs (by decide) (List.prefix_refl _)
  refine ⟨hc, hs, hpc, hps, ?_, ?_⟩
  · rcases h1 with h | h | ⟨c, hcm, -⟩
    · exact absurd h hpc
    · exact h
    · cases hcm
  · rcases h2 with h | h | ⟨c, hcm, -⟩
    · exact absurd h hps
    · exact h
    · cases hcm

end PeerIdent
end Ssh
