import FictionetEngineDhcp.Groups.server_setup_Settings_keep
import Library
import DhcpEngine.Lemmas.Server.CfgOk
import DhcpEngine.Lemmas.Server.Lib
import DhcpEngine.Effect.Builder.Store

/-! # `Settings::keep`, the one place proofs read it

`keep` writes every list of a program's settings to its table and the octets they hold, one
after the other, to one table of octets. `keep_ok`: each row is kept as the program gave it
(`KeptRows`), its octets where its spans say. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect
open DhcpServerReplyCfg (SpanIn spanList)
open DhcpEffect (Keeps Wrote write_ok kindOf octetsOf)

set_option autoImplicit false

namespace DhcpServerSetup

/-- The octets `x` are in `values` where `sp` says. -/
structure Kept (values : Slice U8) (x : List U8) (sp : server.config.Span) : Prop where
  inside : SpanIn values sp
  octets : spanList values.val sp = x

/-- Writes from `at_` to `next` turn `v` into `w`. -/
structure Goes (at_ next : Usize) (v w : Slice U8) : Prop where
  keeps : Keeps at_.val v w
  after : at_.val ≤ next.val
  room : next.val ≤ v.val.length

theorem Goes.trans {a b c : Usize} {u v w : Slice U8} (first : Goes a b u v) (next : Goes b c v w) :
    Goes a c u w :=
  ⟨first.keeps.trans next.keeps first.after, first.after.trans next.after,
    first.keeps.1 ▸ next.room⟩

/-- What is kept before `next` stays through later writes. -/
theorem Goes.later {a b : Usize} {v w z : Slice U8} (first : Goes a b v w) (later :
    Keeps b.val w z) :
    Keeps a.val v z :=
  first.keeps.trans later first.after

theorem goes_of {x : List U8} {at_ next : Usize} {sp : server.config.Span} {v w : Slice U8}
    (wrote : Wrote x at_ next sp v w) (room : at_.val ≤ v.val.length) : Goes at_ next v w := by
  refine ⟨wrote.keeps, wrote.after, ?_⟩
  have held := wrote.held w (.refl _ _)
  have ends := wrote.ends
  by_cases none_ : x = []
  · simpa [ends, none_] using room
  · have := held.inside none_
    rw [wrote.start, held.length, wrote.keeps.1] at this
    omega

theorem kept_of {x : List U8} {at_ next : Usize} {sp : server.config.Span} {v w z : Slice U8}
    (wrote : Wrote x at_ next sp v w) (room : at_.val ≤ v.val.length)
    (later : Keeps next.val w z) : Kept z x sp := by
  have held := wrote.held z later
  have inside : SpanIn z sp := by
    have := (goes_of wrote room).room
    rw [SpanIn, wrote.start, held.length, ← wrote.ends, later.1, wrote.keeps.1]
    exact this
  refine ⟨inside, ?_⟩
  have := held.octets
  rw [DhcpEngineSend.spanOctets] at this
  exact (ite_eq_left inside).symm.trans this

/-! ## The rows of each list -/

structure ParamKept (values : Slice U8) (p : server.setup.Param) (r : server.config.ParamRow) :
    Prop where
  code : r.code = p.code
  value : Kept values p.value.val r.value

structure SubnetKept (values : Slice U8) (p : server.setup.SubnetParam)
    (r : server.config.SubnetParamRow) : Prop where
  pool : r.pool = p.pool
  code : r.code = p.code
  value : Kept values p.value.val r.value

structure ClassKept (values : Slice U8) (p : server.setup.ClassParam)
    (r : server.config.ClassParamRow) : Prop where
  class_ : Kept values p.class.val r.class
  code : r.code = p.code
  value : Kept values p.value.val r.value

/-- A client of the settings, by the key the server keeps for it. -/
def KeyKept (values : Slice U8) : server.setup.ClientKey → server.config.KeySpan → Prop
  | .Id x, k => k.kind = .ClientId ∧ Kept values x.val k.octets
  | .Hardware h, k => k.kind = .Hardware ∧ k.htype = kindOf h ∧ Kept values (octetsOf h) k.octets

structure ClientKept (values : Slice U8) (p : server.setup.ClientParam)
    (r : server.config.ClientParamRow) : Prop where
  pool : r.pool = p.pool
  key : KeyKept values p.client r.key
  code : r.code = p.code
  value : Kept values p.value.val r.value

/-- `row` keeps a row as `R` says. -/
def Keeping {T K : Type} (row : server.setup.Row T K) (R : Slice U8 → T → K → Prop) : Prop :=
  ∀ {t : T} {k : K} {v w : Slice U8} {at_ next : Usize}, at_.val ≤ v.val.length →
    row.keep t v at_ = ok ((k, next), w) →
    Goes at_ next v w ∧ ∀ z, Keeps next.val w z → R z t k

theorem param_keeping : Keeping
    server.setup.Param.Insts.Fictionet_engine_dhcpServerSetupRowParamRow ParamKept := by
  intro t k v w at_ next room run
  obtain ⟨⟨⟨s, n⟩, u⟩, write, run⟩ := bind_ok_iff.1 run
  simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at run
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := run
  have wrote := write_ok write
  exact ⟨goes_of wrote room, fun z later => ⟨rfl, kept_of wrote room later⟩⟩

theorem subnet_keeping : Keeping
    server.setup.SubnetParam.Insts.Fictionet_engine_dhcpServerSetupRowSubnetParamRow
    SubnetKept := by
  intro t k v w at_ next room run
  obtain ⟨⟨⟨s, n⟩, u⟩, write, run⟩ := bind_ok_iff.1 run
  simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at run
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := run
  have wrote := write_ok write
  exact ⟨goes_of wrote room, fun z later => ⟨rfl, rfl, kept_of wrote room later⟩⟩

/-- Two writes, one after the other. -/
private theorem two_writes {x y v u w : Slice U8} {a b c : Usize} {s t : server.config.Span}
    (room : a.val ≤ v.val.length) (first : setup.write x v a = ok ((s, b), u))
    (second : setup.write y u b = ok ((t, c), w)) :
    Goes a c v w ∧ ∀ z, Keeps c.val w z → Kept z x.val s ∧ Kept z y.val t := by
  have w1 := write_ok first
  have w2 := write_ok second
  have g1 := goes_of w1 room
  have room2 : b.val ≤ u.val.length := g1.keeps.1 ▸ g1.room
  have g2 := goes_of w2 room2
  exact ⟨g1.trans g2, fun z later =>
    ⟨kept_of w1 room (g2.later later), kept_of w2 room2 later⟩⟩

theorem class_keeping : Keeping
    server.setup.ClassParam.Insts.Fictionet_engine_dhcpServerSetupRowClassParamRow ClassKept := by
  intro t k v w at_ next room run
  obtain ⟨⟨⟨s, n⟩, u⟩, first, run⟩ := bind_ok_iff.1 run
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨⟨s2, n2⟩, u2⟩, second, run⟩ := bind_ok_iff.1 run
  simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at run
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := run
  obtain ⟨goes, kept⟩ := two_writes room first second
  exact ⟨goes, fun z later => ⟨(kept z later).1, rfl, (kept z later).2⟩⟩

theorem client_keeping : Keeping
    server.setup.ClientParam.Insts.Fictionet_engine_dhcpServerSetupRowClientParamRow
    ClientKept := by
  rintro ⟨pool, client, code, value⟩ k v w at_ next room run
  rcases client with x | ⟨address⟩ | ⟨kind, address⟩ <;>
    simp only [
      server.setup.ClientParam.Insts.Fictionet_engine_dhcpServerSetupRowClientParamRow.keep,
      lift, bind_ok] at run <;> (
    obtain ⟨⟨⟨s, n⟩, u⟩, first, run⟩ := bind_ok_iff.1 run
    simp only [uncurry_apply_pair] at run
    obtain ⟨⟨⟨s2, n2⟩, u2⟩, second, run⟩ := bind_ok_iff.1 run
    simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at run
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := run
    obtain ⟨goes, kept⟩ := two_writes room first second
    refine ⟨goes, fun z later => ⟨rfl, ?_, rfl, (kept z later).2⟩⟩)
  · exact ⟨rfl, (kept z later).1⟩
  · refine ⟨rfl, rfl, ?_⟩
    simpa [octetsOf] using (kept z later).1
  · exact ⟨rfl, rfl, (kept z later).1⟩

/-! ## The lists -/

/-- A row written. -/
theorem update_set {T : Type} {v w : Slice T} {i : Usize} {x : T}
    (run : Slice.update v i x = ok w) : i.val < v.val.length ∧ w.val = v.val.set i.val x := by
  unfold Slice.update at run
  split at run
  · simp at run
  · next old at_ =>
    obtain rfl := ok_inj run
    exact ⟨(List.getElem?_eq_some_iff.mp at_).1, by simp⟩

/-- Each row of `list` from `i` on is in `out` as `R` says, and those before are the rows of
`rows`. -/
structure Filled {T K : Type} (R : T → K → Prop) (i : Nat) (list : List T) (rows out : List K) :
    Prop where
  length : out.length = rows.length
  before : ∀ k < i, out[k]? = rows[k]?
  filled : ∀ k (h : k < list.length), i ≤ k → ∃ r, out[k]? = some r ∧ R list[k] r

theorem Filled.done {T K : Type} {R : T → K → Prop} {i : Nat} {list : List T} {rows : List K}
    (h : list.length ≤ i) : Filled R i list rows rows :=
  ⟨rfl, fun _ _ => rfl, fun k hk hi => by omega⟩

theorem Filled.step {T K : Type} {R : T → K → Prop} {i : Nat} {list : List T} {rows out : List K}
    {r : K} (hi : i < list.length) (room : i < rows.length) (row : R list[i] r)
    (rest : Filled R (i + 1) list (rows.set i r) out) : Filled R i list rows out := by
  refine ⟨by simpa using rest.length, fun k hk => ?_, fun k hk hik => ?_⟩
  · rw [rest.before k (by omega), List.getElem?_set_ne (by omega)]
  · rcases Nat.eq_or_lt_of_le hik with rfl | past
    · exact ⟨r, by rw [rest.before i (by omega), List.getElem?_set_self room], row⟩
    · exact rest.filled k hk past

theorem Filled.all {T K : Type} {R : T → K → Prop} {list : List T} {rows out : List K}
    (h : Filled R 0 list rows out) (size : rows.length = list.length) :
    List.Forall₂ R list out := by
  have length := h.length
  have filled : ∀ k (hk : k < list.length), ∃ r, out[k]? = some r ∧ R list[k] r :=
    fun k hk => h.filled k hk (Nat.zero_le k)
  rw [size] at length
  clear h size rows
  induction list generalizing out with
  | nil => rw [List.length_eq_zero_iff.mp length]; exact .nil
  | cons a list ih =>
    cases out with
    | nil => simp at length
    | cons b out =>
      obtain ⟨r, hr, row⟩ := filled 0 (Nat.succ_pos _)
      obtain rfl := by simpa using hr
      exact .cons row (ih (by simpa using length) fun k hk => filled (k + 1) (Nat.succ_lt_succ hk))

private theorem keep_each_loop_ok {T K : Type} {row : server.setup.Row T K}
    {R : Slice U8 → T → K → Prop} (keeping : Keeping row R) {list : Slice T} (n : Nat) :
    ∀ {rows out : Slice K} {v w : Slice U8} {at_ next i : Usize}, list.val.length - i.val = n →
      at_.val ≤ v.val.length →
      server.setup.keep_each_loop row list rows v at_ i = ok (next, out, w) →
      Goes at_ next v w ∧
        ∀ z, Keeps next.val w z → Filled (R z) i.val list.val rows.val out.val := by
  induction n with
  | zero =>
    intro rows out v w at_ next i size room run
    rw [server.setup.keep_each_loop, ite_eq_right (by rw [len_lt]; omega)] at run
    simp only [ok.injEq, Prod.mk.injEq] at run
    obtain ⟨rfl, rfl, rfl⟩ := run
    exact ⟨⟨.refl _ _, le_rfl, room⟩, fun _ _ => .done (by omega)⟩
  | succ n ih =>
    intro rows out v w at_ next i size room run
    have hi : i.val < list.val.length := by omega
    rw [server.setup.keep_each_loop, ite_eq_left ((len_lt list i).2 hi), index_ok list i hi,
      bind_ok] at run
    obtain ⟨⟨⟨k, n1⟩, u⟩, keep, run⟩ := bind_ok_iff.1 run
    simp only [uncurry_apply_pair] at run
    obtain ⟨⟨old, back⟩, open_, run⟩ := bind_ok_iff.1 run
    simp only [uncurry_apply_pair] at run
    obtain ⟨s, put, run⟩ := bind_ok_iff.1 run
    obtain ⟨j, step, run⟩ := bind_ok_iff.1 run
    obtain ⟨j', step', next_⟩ := DhcpServerEffect.next i (by have := list.property; omega)
    cases ok_inj (step.symm.trans step')
    have same : (back old).val = rows.val.set i.val old := by
      unfold Slice.index_mut_usize at open_
      obtain ⟨x, -, open_⟩ := bind_ok_iff.1 open_
      simp only [ok.injEq, Prod.mk.injEq] at open_
      obtain ⟨rfl, rfl⟩ := open_
      simp
    obtain ⟨inside, set⟩ := update_set put
    rw [same, List.length_set] at inside
    rw [same, List.set_set] at set
    obtain ⟨g1, kept⟩ := keeping room keep
    obtain ⟨g2, rest⟩ := ih (by omega) (g1.keeps.1 ▸ g1.room) run
    refine ⟨g1.trans g2, fun z later => .step hi inside (kept z (g2.later later)) ?_⟩
    have := rest z later
    rwa [set, next_] at this

/-- `keep_each`, on a table as long as the list. -/
theorem keep_each_ok {T K : Type} {row : server.setup.Row T K} {R : Slice U8 → T → K → Prop}
    (keeping : Keeping row R) {list : Slice T} {rows out : Slice K} {v w : Slice U8}
    {at_ next : Usize} (size : rows.val.length = list.val.length) (room : at_.val ≤ v.val.length)
    (run : server.setup.keep_each row list rows v at_ = ok (next, out, w)) :
    Goes at_ next v w ∧ ∀ z, Keeps next.val w z → List.Forall₂ (R z) list.val out.val := by
  obtain ⟨goes, filled⟩ := keep_each_loop_ok keeping _ rfl room run
  exact ⟨goes, fun z later => (filled z later).all size⟩

private theorem keep_pools_loop_ok {list : Slice server.setup.Pool} (n : Nat) :
    ∀ {rows out : Slice server.config.PoolRow} {i : Usize}, list.val.length - i.val = n →
      server.setup.keep_pools_loop list rows i = ok (.Ok (), out) →
      Filled (fun p r => server.setup.Pool.row p = ok (.Ok r)) i.val list.val rows.val
        out.val := by
  induction n with
  | zero =>
    intro rows out i size run
    rw [server.setup.keep_pools_loop, ite_eq_right (by rw [len_lt]; omega)] at run
    simp only [ok.injEq, Prod.mk.injEq, true_and] at run
    exact run ▸ .done (by omega)
  | succ n ih =>
    intro rows out i size run
    have hi : i.val < list.val.length := by omega
    rw [server.setup.keep_pools_loop, ite_eq_left ((len_lt list i).2 hi), index_ok list i hi,
      bind_ok] at run
    obtain ⟨r, row, run⟩ := bind_ok_iff.1 run
    cases r with
    | Err e => simp at run
    | Ok r =>
      obtain ⟨s, put, run⟩ := bind_ok_iff.1 run
      obtain ⟨j, step, run⟩ := bind_ok_iff.1 run
      obtain ⟨j', step', next_⟩ := DhcpServerEffect.next i (by have := list.property; omega)
      cases ok_inj (step.symm.trans step')
      obtain ⟨inside, set⟩ := update_set put
      refine .step hi inside row ?_
      have := ih (by omega) run
      rwa [set, next_] at this

/-- What the configuration `c` has of the lists of the settings `s`. -/
structure KeptRows (s : server.setup.Settings) (c : server.config.Config) : Prop where
  pools : List.Forall₂ (fun p r => server.setup.Pool.row p = ok (.Ok r)) s.pools.val c.pools.val
  explicit : List.Forall₂ (ParamKept c.values) s.parameters.val c.explicit.val
  clients : List.Forall₂ (ClientKept c.values) s.client_parameters.val c.clients.val
  classes : List.Forall₂ (ClassKept c.values) s.class_parameters.val c.classes.val
  subnets : List.Forall₂ (SubnetKept c.values) s.subnet_parameters.val c.subnets.val
  sname : ∀ sp : server.config.Span, sp.start.val = 0 →
    sp.length.val = s.server_name.val.length → Kept c.values s.server_name.val sp
  file : ∀ sp : server.config.Span, sp.start.val = s.server_name.val.length →
    sp.length.val = s.boot_file.val.length → Kept c.values s.boot_file.val sp

/-- A write is kept where any span of the same numbers says. -/
private theorem kept_at {x : List U8} {values : Slice U8} {sp sp' : server.config.Span}
    (h : Kept values x sp) (start : sp'.start.val = sp.start.val)
    (length : sp'.length.val = sp.length.val) : Kept values x sp' := by
  obtain ⟨a, b⟩ := sp
  obtain ⟨a', b'⟩ := sp'
  obtain rfl := UScalar.eq_of_val_eq start
  obtain rfl := UScalar.eq_of_val_eq length
  exact h

/-- The effect lemma of `Settings::keep`, on tables as long as the lists. -/
theorem keep_ok {s : server.setup.Settings} {pools pools' : Slice server.config.PoolRow}
    {values values' : Slice U8} {explicit explicit' : Slice server.config.ParamRow}
    {clients clients' : Slice server.config.ClientParamRow}
    {classes classes' : Slice server.config.ClassParamRow}
    {subnets subnets' : Slice server.config.SubnetParamRow}
    (pools_ : pools.val.length = s.pools.val.length)
    (explicit_ : explicit.val.length = s.parameters.val.length)
    (clients_ : clients.val.length = s.client_parameters.val.length)
    (classes_ : classes.val.length = s.class_parameters.val.length)
    (subnets_ : subnets.val.length = s.subnet_parameters.val.length)
    (run : server.setup.Settings.keep s pools values explicit clients classes subnets =
      ok (.Ok (), pools', values', explicit', clients', classes', subnets'))
    (rules : server.config.Rules) :
    values'.val.length = values.val.length ∧
      KeptRows s ⟨pools', values', explicit', clients', classes', subnets', rules⟩ := by
  unfold server.setup.Settings.keep at run
  obtain ⟨⟨r, p⟩, w0, run⟩ := bind_ok_iff.1 run
  cases r with
  | Err e => simp [Library.result_branch_err, Library.result_residual_same] at run
  | Ok u =>
    simp only [uncurry_apply_pair, Library.result_branch_ok, bind_ok] at run
    obtain ⟨⟨⟨sp1, a1⟩, v1⟩, w1, run⟩ := bind_ok_iff.1 run
    simp only [uncurry_apply_pair] at run
    obtain ⟨⟨⟨sp2, a2⟩, v2⟩, w2, run⟩ := bind_ok_iff.1 run
    simp only [uncurry_apply_pair] at run
    obtain ⟨⟨a3, e, v3⟩, w3, run⟩ := bind_ok_iff.1 run
    simp only [uncurry_apply_pair] at run
    obtain ⟨⟨a4, c, v4⟩, w4, run⟩ := bind_ok_iff.1 run
    simp only [uncurry_apply_pair] at run
    obtain ⟨⟨a5, k, v5⟩, w5, run⟩ := bind_ok_iff.1 run
    simp only [uncurry_apply_pair] at run
    obtain ⟨⟨a6, n, v6⟩, w6, run⟩ := bind_ok_iff.1 run
    simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq, true_and] at run
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := run
    have wrote1 := write_ok w1
    have g1 := goes_of wrote1 (Nat.zero_le _)
    have room1 : a1.val ≤ v1.val.length := g1.keeps.1 ▸ g1.room
    have wrote2 := write_ok w2
    have g2 := goes_of wrote2 room1
    obtain ⟨g3, explicit⟩ := keep_each_ok param_keeping explicit_ (g2.keeps.1 ▸ g2.room) w3
    obtain ⟨g4, clients⟩ := keep_each_ok client_keeping clients_ (g3.keeps.1 ▸ g3.room) w4
    obtain ⟨g5, classes⟩ := keep_each_ok class_keeping classes_ (g4.keeps.1 ▸ g4.room) w5
    obtain ⟨g6, subnets⟩ := keep_each_ok subnet_keeping subnets_ (g5.keeps.1 ▸ g5.room) w6
    have last : Keeps a6.val v6 v6 := .refl _ _
    have k5 := g6.later last
    have k4 := g5.later k5
    have k3 := g4.later k4
    have k2 := g3.later k3
    have sname := kept_of wrote1 (Nat.zero_le _) (g2.later k2)
    have file := kept_of wrote2 room1 k2
    have ends := wrote1.ends
    refine ⟨(g1.later (g2.later k2)).1, (keep_pools_loop_ok _ rfl w0).all pools_, explicit _ k3,
      clients _ k4,
      classes _ k5, subnets _ last, fun sp start length => ?_, fun sp start length => ?_⟩
    · refine kept_at sname (by rw [start, wrote1.start]; rfl) ?_
      rw [length, (wrote1.held _ (.refl _ _)).length]
    · refine kept_at file ?_ (by rw [length, (wrote2.held _ (.refl _ _)).length])
      rw [start, wrote2.start, ends]
      exact (Nat.zero_add _).symm

end DhcpServerSetup
