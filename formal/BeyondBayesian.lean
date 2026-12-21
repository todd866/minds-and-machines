/- Ian Todd, Minds and Machines 36, 45 (2026). DOI 10.1007/s11023-026-09801-z.
Mathematical models of the arguments. See the section map in README.md. -/
namespace BeyondBayesian

universe u v w z

/-! ## 1. Causal Realisation, Quotients, and Marr's Levels (§1, §2.1–2.4, §5.2) -/

structure Tolerance (O : Type z) where
  ok   : O → O → Prop
  refl : ∀ o, ok o o
  symm : ∀ {a b}, ok a b → ok b a

def Tolerance.exact (O : Type z) : Tolerance O where
  ok   := Eq
  refl := fun _ => rfl
  symm := fun h => h.symm

def ratTol (ε : Rat) (hε : 0 ≤ ε) : Tolerance Rat where
  ok a b := -ε ≤ a - b ∧ a - b ≤ ε
  refl a := by grind
  symm := by intro a b h; grind

def CausallyAdequate {H : Type u} {S : Type v} {P : Type w} {O : Type z}
    (φ : H → S) (trans : H → P → O) (tol : Tolerance O) : Prop :=
  ∀ h₁ h₂ p, φ h₁ = φ h₂ → tol.ok (trans h₁ p) (trans h₂ p)

def StateCollision {H : Type u} {S : Type v} {P : Type w} {O : Type z}
    (φ : H → S) (trans : H → P → O) (tol : Tolerance O) : Prop :=
  ∃ h₁ h₂ p, φ h₁ = φ h₂ ∧ ¬ tol.ok (trans h₁ p) (trans h₂ p)

theorem collision_refutes_adequacy {H : Type u} {S : Type v} {P : Type w} {O : Type z}
    (φ : H → S) (trans : H → P → O) (tol : Tolerance O)
    (hcol : StateCollision φ trans tol) : ¬ CausallyAdequate φ trans tol := by
  intro had
  obtain ⟨h₁, h₂, p, hφ, hneq⟩ := hcol
  exact hneq (had h₁ h₂ p hφ)

def Refines {H : Type u} {S : Type v} {S' : Type w} (φ' : H → S') (φ : H → S) : Prop :=
  ∀ h₁ h₂, φ' h₁ = φ' h₂ → φ h₁ = φ h₂

theorem refinement_preserves_adequacy {H : Type u} {S : Type v} {S' : Type v} {P : Type w} {O : Type z}
    (φ : H → S) (φ' : H → S') (trans : H → P → O) (tol : Tolerance O)
    (href : Refines φ' φ) (had : CausallyAdequate φ trans tol) :
    CausallyAdequate φ' trans tol := by
  intro h₁ h₂ p hφ'
  exact had h₁ h₂ p (href h₁ h₂ hφ')

theorem adequate_mapping_separates_collision {H : Type u} {S' : Type v} {P : Type w} {O : Type z}
    (ψ : H → S') (trans : H → P → O) (tol : Tolerance O)
    (h₁ h₂ : H) (p : P) (hcol : ¬ tol.ok (trans h₁ p) (trans h₂ p))
    (had : CausallyAdequate ψ trans tol) : ψ h₁ ≠ ψ h₂ := by
  intro heq
  exact hcol (had h₁ h₂ p heq)

theorem adequate_mapping_cannot_factor_through_failed_quotient
    {H : Type u} {S : Type v} {S' : Type v} {P : Type w} {O : Type z}
    (φ : H → S) (ψ : H → S') (trans : H → P → O) (tol : Tolerance O)
    (hcol : StateCollision φ trans tol) (had : CausallyAdequate ψ trans tol) :
    ¬ ∃ f : S → S', ∀ h, ψ h = f (φ h) := by
  rintro ⟨f, hf⟩
  obtain ⟨h₁, h₂, p, hφ, hneq⟩ := hcol
  have hψ : ψ h₁ = ψ h₂ := by rw [hf h₁, hf h₂, hφ]
  exact hneq (had h₁ h₂ p hψ)

theorem richer_refinement_can_restore_adequacy :
    ∃ (φ : (Bool × Bool) → Bool) (φ' : (Bool × Bool) → (Bool × Bool))
      (trans : (Bool × Bool) → Bool → Bool),
      Refines φ' φ ∧
      StateCollision φ trans (Tolerance.exact Bool) ∧
      CausallyAdequate φ' trans (Tolerance.exact Bool) := by
  refine ⟨Prod.fst, id, fun h p => xor h.1 (h.2 && p), ?_, ?_, ?_⟩
  · intro h₁ h₂ h; exact congrArg Prod.fst h
  · exact ⟨(false, false), (false, true), true, rfl, by simp [Tolerance.exact]⟩
  · intro h₁ h₂ p h
    simp only [id_eq] at h
    simp [Tolerance.exact, h]

theorem behavioral_fit_does_not_entail_realisation :
    ∃ (beh : (Bool × Bool) → Bool) (modelBeh : Bool → Bool)
      (φ : (Bool × Bool) → Bool) (trans : (Bool × Bool) → Bool → Bool),
      (∀ h, beh h = modelBeh (φ h)) ∧
      (∀ h, trans h false = beh h) ∧
      ¬ CausallyAdequate φ trans (Tolerance.exact Bool) := by
  refine ⟨Prod.fst, id, Prod.fst, fun h p => if p then h.2 else h.1, ?_, ?_, ?_⟩
  · intro h; rfl
  · intro h; rfl
  · intro had
    have h := had (false, false) (false, true) true rfl
    cases h

/-! ## 2. Universal Formal Closure & Representation Growth (§3) -/

def Iter {α : Type u} (T : α → α → Prop) : Nat → (α → Prop) → (α → Prop)
  | 0,     S₀ => S₀
  | t + 1, S₀ => fun y => ∃ x, Iter T t S₀ x ∧ T x y

def Reachable {α : Type u} (S₀ : α → Prop) (T : α → α → Prop) (x : α) : Prop :=
  ∃ t : Nat, Iter T t S₀ x

def ClosedUnder {α : Type u} (T : α → α → Prop) (A : α → Prop) : Prop :=
  ∀ x y, A x → T x y → A y

theorem reachable_contains_init {α : Type u} (S₀ : α → Prop) (T : α → α → Prop) :
    ∀ x, S₀ x → Reachable S₀ T x :=
  fun _ hx => ⟨0, hx⟩

theorem reachable_closed_under_T {α : Type u} (S₀ : α → Prop) (T : α → α → Prop) :
    ClosedUnder T (Reachable S₀ T) := by
  intro x y ⟨t, ht⟩ hxy
  exact ⟨t + 1, x, ht, hxy⟩

theorem iter_subset_of_closed {α : Type u} (S₀ : α → Prop) (T : α → α → Prop) (A : α → Prop)
    (hinit : ∀ x, S₀ x → A x) (hclosed : ClosedUnder T A) :
    ∀ t x, Iter T t S₀ x → A x := by
  intro t
  induction t with
  | zero => exact hinit
  | succ t ih =>
    intro y ⟨x, hx, hxy⟩
    exact hclosed x y (ih x hx) hxy

theorem reachable_is_least_closed {α : Type u} (S₀ : α → Prop) (T : α → α → Prop) (A : α → Prop)
    (hinit : ∀ x, S₀ x → A x) (hclosed : ClosedUnder T A) :
    ∀ x, Reachable S₀ T x → A x := by
  intro x ⟨t, ht⟩
  exact iter_subset_of_closed S₀ T A hinit hclosed t x ht

theorem reachable_unique {α : Type u} (S₀ : α → Prop) (T : α → α → Prop) (R : α → Prop)
    (hinit : ∀ x, S₀ x → R x) (hclosed : ClosedUnder T R)
    (hleast : ∀ A, (∀ x, S₀ x → A x) → ClosedUnder T A → ∀ x, R x → A x) :
    ∀ x, R x ↔ Reachable S₀ T x := by
  intro x
  constructor
  · exact hleast (Reachable S₀ T) (reachable_contains_init S₀ T) (reachable_closed_under_T S₀ T) x
  · exact reachable_is_least_closed S₀ T R hinit hclosed x

def birthInit : List Nat → Prop := fun l => l = []
def birthStep : List Nat → List Nat → Prop := fun l l' => l' = l.length :: l

theorem growing_representation_unbounded_in_fixed_closure :
    ClosedUnder birthStep (Reachable birthInit birthStep) ∧
    ∀ k : Nat, ∃ x : List Nat, Reachable birthInit birthStep x ∧ x.length ≥ k := by
  constructor
  · exact reachable_closed_under_T birthInit birthStep
  · intro k
    suffices h : ∀ n : Nat, ∃ x : List Nat, Iter birthStep n birthInit x ∧ x.length = n by
      obtain ⟨x, hx, hlen⟩ := h k
      exact ⟨x, ⟨k, hx⟩, by omega⟩
    intro n
    induction n with
    | zero => exact ⟨[], rfl, rfl⟩
    | succ n ih =>
      obtain ⟨x, hx, hlen⟩ := ih
      exact ⟨x.length :: x, ⟨x, hx, rfl⟩, by simp [hlen]⟩

inductive ModelKind where
  | bayesian
  | coupledDynamical
  | recurrentNetwork

structure SpecifiedModel (α : Type u) where
  kind : ModelKind
  init : α → Prop
  step : α → α → Prop

theorem closure_holds_for_all_model_kinds {α : Type u} (m : SpecifiedModel α) :
    ClosedUnder m.step (Reachable m.init m.step) :=
  reachable_closed_under_T m.init m.step

/-! ## 3. Projection Underdetermination, Cue Combination, Prior Individuation, and Blankets (§4, §6.1, §8) -/

theorem projection_underdetermines_mechanism
    {In Obs Score : Type u} {M : Type v}
    (obsOut : M → In → Obs)
    (evalDataset : (List (In × Obs)) → Score)
    (m₁ m₂ : M)
    (hagree : ∀ x, obsOut m₁ x = obsOut m₂ x)
    (xs : List In) :
    evalDataset (xs.map fun x => (x, obsOut m₁ x)) =
    evalDataset (xs.map fun x => (x, obsOut m₂ x)) := by
  congr 1
  exact List.map_congr_left (fun x _ => by rw [hagree x])

def bayesCueMean (x₁ x₂ τ₁ τ₂ : Rat) : Rat :=
  (τ₁ * x₁ + τ₂ * x₂) / (τ₁ + τ₂)

def heuristicCueMean (x₁ x₂ w₁ w₂ : Rat) : Rat :=
  w₁ * x₁ + w₂ * x₂

theorem cue_combination_observational_equivalence (x₁ x₂ τ₁ τ₂ : Rat) (_hpos : τ₁ + τ₂ ≠ 0) :
    bayesCueMean x₁ x₂ τ₁ τ₂ =
    heuristicCueMean x₁ x₂ (τ₁ / (τ₁ + τ₂)) (τ₂ / (τ₁ + τ₂)) := by
  unfold bayesCueMean heuristicCueMean
  grind

theorem cue_combination_separates_under_reliability_shift
    (x₁ x₂ τ₁ τ₂ τ₁' τ₂' : Rat)
    (h1 : τ₁ + τ₂ ≠ 0) (h2 : τ₁' + τ₂' ≠ 0)
    (hx : x₁ ≠ x₂) (hratio : τ₁ * τ₂' ≠ τ₁' * τ₂) :
    bayesCueMean x₁ x₂ τ₁' τ₂' ≠
    heuristicCueMean x₁ x₂ (τ₁ / (τ₁ + τ₂)) (τ₂ / (τ₁ + τ₂)) := by
  unfold bayesCueMean heuristicCueMean
  intro heq
  have h1' : (τ₁' * x₁ + τ₂' * x₂) / (τ₁' + τ₂') = (τ₁ * x₁ + τ₂ * x₂) / (τ₁ + τ₂) := by
    grind
  have hcross : (τ₁' * x₁ + τ₂' * x₂) * (τ₁ + τ₂) = (τ₁ * x₁ + τ₂ * x₂) * (τ₁' + τ₂') := by
    grind
  have hdiff : (τ₁' * τ₂ - τ₁ * τ₂') * (x₁ - x₂) = 0 := by grind
  grind

def priorA : Fin 4 → Rat
  | ⟨0, _⟩ => 1 / 2
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1 / 2
  | ⟨3, _⟩ => 0

def priorB : Fin 4 → Rat
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1 / 2
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 1 / 2

def projObs : Fin 4 → Bool
  | ⟨0, _⟩ => false
  | ⟨1, _⟩ => false
  | ⟨2, _⟩ => true
  | ⟨3, _⟩ => true

def pushforwardProb (p : Fin 4 → Rat) (b : Bool) : Rat :=
  (if projObs ⟨0, by decide⟩ == b then p ⟨0, by decide⟩ else 0) +
  (if projObs ⟨1, by decide⟩ == b then p ⟨1, by decide⟩ else 0) +
  (if projObs ⟨2, by decide⟩ == b then p ⟨2, by decide⟩ else 0) +
  (if projObs ⟨3, by decide⟩ == b then p ⟨3, by decide⟩ else 0)

theorem prior_individuation_underdetermined :
    (∀ s, 0 ≤ priorA s) ∧ (∀ s, 0 ≤ priorB s) ∧
    (priorA ⟨0, by decide⟩ + priorA ⟨1, by decide⟩ + priorA ⟨2, by decide⟩ + priorA ⟨3, by decide⟩ = 1) ∧
    (priorB ⟨0, by decide⟩ + priorB ⟨1, by decide⟩ + priorB ⟨2, by decide⟩ + priorB ⟨3, by decide⟩ = 1) ∧
    (∀ b : Bool, pushforwardProb priorA b = pushforwardProb priorB b) ∧
    (priorA ≠ priorB) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ⟨i, hi⟩
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ => simp [priorA]; try grind
  · intro ⟨i, hi⟩
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ => simp [priorB]; try grind
  · simp [priorA]; grind
  · simp [priorB]; grind
  · intro b
    cases b <;> (simp [pushforwardProb, projObs, priorA, priorB]; grind)
  · intro h
    have h0 := congrFun h ⟨0, by decide⟩
    simp [priorA, priorB] at h0
    grind

inductive Region where
  | internal
  | blanket
  | external
  deriving DecidableEq

def BlanketSeparated (edge : Region → Region → Bool) : Prop :=
  edge .internal .external = false ∧ edge .external .internal = false

def standardBlanketEdge : Region → Region → Bool
  | .internal, .external => false
  | .external, .internal => false
  | _, _ => true

theorem markov_blanket_does_not_fix_internal_mechanism :
    BlanketSeparated standardBlanketEdge ∧
    ∃ (updInfer updPassive : Bool → Bool → Bool),
      updInfer ≠ updPassive ∧
      (∀ i b, updInfer i b = xor i b) ∧
      (∀ i b, updPassive i b = b) := by
  refine ⟨⟨rfl, rfl⟩, fun i b => xor i b, fun _ b => b, ?_, fun _ _ => rfl, fun _ _ => rfl⟩
  intro h
  have h0 := congrFun (congrFun h true) false
  exact absurd h0 (by decide)

/-! ## 4. Clocking, Coarse-State Forecast Limit, and Temporal Grain (§5.2, §6.2, §7.2) -/

theorem clocked_window_implies_adequacy
    {S : Type u} {O : Type z} (bin : Rat → Nat) (step : S → Nat → O) :
    CausallyAdequate (fun h : S × Rat => (h.1, bin h.2))
                     (fun (h : S × Rat) (_ : Unit) => step h.1 (bin h.2))
                     (Tolerance.exact O) := by
  intro ⟨s₁, t₁⟩ ⟨s₂, t₂⟩ _ heq
  have hs : s₁ = s₂ := congrArg Prod.fst heq
  have hb : bin t₁ = bin t₂ := congrArg Prod.snd heq
  simp [Tolerance.exact, hs, hb]

theorem coarse_single_valued_forecast_fails {H : Type u} {S : Type v} {O : Type z}
    (φ : H → S) (fut : H → O) (h₁ h₂ : H)
    (hproj : φ h₁ = φ h₂) (hdiv : fut h₁ ≠ fut h₂) :
    ¬ ∃ f : S → O, f (φ h₁) = fut h₁ ∧ f (φ h₂) = fut h₂ := by
  rintro ⟨f, hf₁, hf₂⟩
  rw [hproj] at hf₁
  exact hdiv (hf₁.symm.trans hf₂)

theorem coarse_probabilistic_forecast_exists {H : Type u} {S : Type v} {O : Type z}
    [DecidableEq O]
    (φ : H → S) (fut : H → O) (h₁ h₂ : H)
    (hdiv : fut h₁ ≠ fut h₂) :
    ∃ dist : S → O → Rat,
      (∀ s o, 0 ≤ dist s o) ∧
      (dist (φ h₁) (fut h₁) + dist (φ h₁) (fut h₂) = 1) ∧
      (0 < dist (φ h₁) (fut h₁)) ∧
      (0 < dist (φ h₂) (fut h₂)) ∧
      (φ h₁ = φ h₂ → dist (φ h₁) = dist (φ h₂)) := by
  refine ⟨fun _ o => if o = fut h₁ then (1 : Rat) / 2 else if o = fut h₂ then (1 : Rat) / 2 else 0,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro _ o
    by_cases h1 : o = fut h₁
    · simp [h1]; grind
    · by_cases h2 : o = fut h₂
      · simp [h2]; grind
      · simp [h1, h2]
  · simp [hdiv.symm]; grind
  · simp; grind
  · simp [hdiv.symm]; grind
  · intro _; rfl

theorem phase_grain_separates_windowed_and_enriched :
    let trans : (Nat × Bool) → Bool → Bool := fun h p => if p then h.2 else (h.1 % 2 == 0)
    StateCollision (Prod.fst : Nat × Bool → Nat) trans (Tolerance.exact Bool) ∧
    CausallyAdequate (id : Nat × Bool → Nat × Bool) trans (Tolerance.exact Bool) := by
  constructor
  · exact ⟨(0, false), (0, true), true, rfl, by simp [Tolerance.exact]⟩
  · intro h₁ h₂ p heq
    simp only [id_eq] at heq
    simp [Tolerance.exact, heq]

/-! ## 5. Ashby's Requisite Variety & Conant–Ashby Location Neutrality (§1, §7.1) -/

theorem fin_injective_le {n m : Nat} (f : Fin n → Fin m)
    (hinj : ∀ a b, f a = f b → a = b) : n ≤ m := by
  have hnd : ((List.finRange n).map f).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    exact List.Pairwise.imp (fun {a b} hab e => hab (hinj a b e)) (List.nodup_finRange n)
  have hsub : (List.finRange n).map f ⊆ List.finRange m :=
    fun y _ => List.mem_finRange y
  have hle := List.Nodup.length_le_of_subset hnd hsub
  rw [List.length_map, List.length_finRange, List.length_finRange] at hle
  exact hle

theorem ashby_requisite_variety_exact {n m : Nat} {O : Type u}
    (plant : Fin n → Fin m → O) (Good : O → Prop)
    (reg : Fin n → Fin m)
    (hgood : ∀ d, Good (plant d (reg d)))
    (hunique : ∀ d₁ d₂ r, Good (plant d₁ r) → Good (plant d₂ r) → d₁ = d₂) :
    n ≤ m := by
  apply fin_injective_le reg
  intro d₁ d₂ hreg
  exact hunique d₁ d₂ (reg d₁) (hgood d₁) (hreg ▸ hgood d₂)

theorem ashby_requisite_variety_with_tolerance {n m k : Nat} {O : Type u}
    (plant : Fin n → Fin m → O) (Good : O → Prop)
    (reg : Fin n → Fin m)
    (_hgood : ∀ d, Good (plant d (reg d)))
    (hcap : ∀ r : Fin m, ((List.finRange n).filter (fun d => reg d == r)).length ≤ k) :
    n ≤ m * k := by
  have hsum_eq : ∀ (rs : List (Fin m)) (ds : List (Fin n)),
      (∀ d ∈ ds, reg d ∈ rs) → rs.Nodup →
      ds.length = (rs.map (fun r => (ds.filter (fun d => reg d == r)).length)).foldr (· + ·) 0 := by
    intro rs
    induction rs with
    | nil =>
      intro ds hmem _
      cases ds with
      | nil => rfl
      | cons d _ => exact absurd (hmem d (by simp)) (by simp)
    | cons r rs ih =>
      intro ds hmem hnd
      rw [List.nodup_cons] at hnd
      have hsplit : ds.length =
          (ds.filter (fun d => reg d == r)).length +
          (ds.filter (fun d => !(reg d == r))).length := by
        clear ih hmem hnd
        induction ds with
        | nil => simp
        | cons d rest ihr =>
          simp only [List.length_cons, List.filter_cons]
          cases h : (reg d == r) <;> simp <;> omega
      have hrest_mem : ∀ d ∈ ds.filter (fun d => !(reg d == r)), reg d ∈ rs := by
        intro d hd
        rw [List.mem_filter] at hd
        rcases List.mem_cons.mp (hmem d hd.1) with heq | htail
        · simp [heq] at hd
        · exact htail
      have hfilter_eq : ∀ r' ∈ rs,
          ((ds.filter (fun d => !(reg d == r))).filter (fun d => reg d == r')).length =
          (ds.filter (fun d => reg d == r')).length := by
        intro r' hr'
        have hne : r ≠ r' := fun h => hnd.1 (h ▸ hr')
        congr 1
        rw [List.filter_filter]
        apply List.filter_congr
        intro d _
        by_cases hrr : reg d = r'
        · simp [hrr, hne.symm]
        · simp [hrr]
      simp only [List.map_cons, List.foldr_cons]
      rw [hsplit]
      congr 1
      rw [ih (ds.filter (fun d => !(reg d == r))) hrest_mem hnd.2]
      congr 1
      exact List.map_congr_left hfilter_eq
  have hbound : ∀ (rs : List (Fin m)),
      (∀ r ∈ rs, ((List.finRange n).filter (fun d => reg d == r)).length ≤ k) →
      (rs.map (fun r => ((List.finRange n).filter (fun d => reg d == r)).length)).foldr (· + ·) 0
      ≤ rs.length * k := by
    intro rs
    induction rs with
    | nil => intro _; simp
    | cons r rs ih =>
      intro hc
      simp only [List.map_cons, List.foldr_cons, List.length_cons]
      have hr := hc r (by simp)
      have hrs := ih (fun r' hr' => hc r' (by simp [hr']))
      have hmul : (rs.length + 1) * k = rs.length * k + k := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
  have h1 := hsum_eq (List.finRange m) (List.finRange n)
    (fun d _ => List.mem_finRange (reg d)) (List.nodup_finRange m)
  have h2 := hbound (List.finRange m) (fun r _ => hcap r)
  rw [List.length_finRange] at h1 h2
  omega

structure InternalRealisation (D R S : Type u) where
  encode : D → S
  act    : S → R

structure CoupledRealisation (D R E : Type u) where
  relState : D → E
  respond  : E → R

theorem conant_ashby_location_neutrality {D R : Type u} (reg : D → R) :
    (∃ (ir : InternalRealisation D R R), ∀ d, ir.act (ir.encode d) = reg d) ∧
    (∃ (cr : CoupledRealisation D R R), ∀ d, cr.respond (cr.relState d) = reg d) := by
  exact ⟨⟨⟨reg, id⟩, fun _ => rfl⟩, ⟨⟨reg, id⟩, fun _ => rfl⟩⟩

/-! ## 6. Section 9 Empirical Commitments: Decision Logic of the Portfolio (§9, §9.1–9.4) -/

structure Interval where
  lo : Rat
  hi : Rat
  valid : lo ≤ hi

def AddedPower (iv : Interval) (δ : Rat) : Prop := δ < iv.lo
def BlockEquiv (iv : Interval) (δ : Rat) : Prop := iv.hi < δ
def Inconclusive (iv : Interval) (δ : Rat) : Prop := iv.lo ≤ δ ∧ δ ≤ iv.hi

theorem equivalence_trichotomy (iv : Interval) (δ : Rat) :
    (AddedPower iv δ ∨ BlockEquiv iv δ ∨ Inconclusive iv δ) ∧
    ¬ (AddedPower iv δ ∧ BlockEquiv iv δ) ∧
    ¬ (AddedPower iv δ ∧ Inconclusive iv δ) ∧
    ¬ (BlockEquiv iv δ ∧ Inconclusive iv δ) := by
  have hv := iv.valid
  unfold AddedPower BlockEquiv Inconclusive
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases h1 : δ < iv.lo
    · exact Or.inl h1
    · by_cases h2 : iv.hi < δ
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨by grind, by grind⟩)
  · intro ⟨h1, h2⟩; grind
  · intro ⟨h1, h2, _⟩; grind
  · intro ⟨h1, _, h2⟩; grind

theorem individual_equiv_does_not_imply_block_equiv :
    ∃ (unique₁ unique₂ joint δ : Rat),
      0 < δ ∧ unique₁ < δ ∧ unique₂ < δ ∧ δ < joint := by
  exact ⟨0, 0, 1, 1 / 2, by grind, by grind, by grind, by grind⟩

theorem downstream_refresh_screening_fails_collision :
    let unperturbed : Bool → (Bool × Bool) := fun r => (r, r)
    let trans : (Bool × Bool) → Bool → Bool := fun sr p => if p then sr.2 else sr.1
    (∀ r, trans (unperturbed r) false = (unperturbed r).1 ∧
          trans (unperturbed r) true  = (unperturbed r).1) ∧
    StateCollision (Prod.fst : Bool × Bool → Bool) trans (Tolerance.exact Bool) := by
  constructor
  · intro r; exact ⟨rfl, rfl⟩
  · exact ⟨(false, false), (false, true), true, rfl, by simp [Tolerance.exact]⟩

def TaskConstitutive {Mech : Type u} (succeeds : Mech → Bool → Prop) : Prop :=
  ∀ m : Mech, ¬ succeeds m false

theorem task_constitutive_severance_non_discriminating {Mech : Type u}
    (succeeds : Mech → Bool → Prop) (hconst : TaskConstitutive succeeds)
    (m₁ m₂ : Mech) :
    (¬ succeeds m₁ false) ↔ (¬ succeeds m₂ false) :=
  ⟨fun _ => hconst m₂, fun _ => hconst m₁⟩

def cappedTime (success : Bool) (t tMax : Rat) : Rat :=
  if success then t else tMax

theorem capped_time_prevents_fast_failure_gaming (t tMax : Rat) (hle : t ≤ tMax) :
    t ≤ cappedTime false t tMax ∧ cappedTime false t tMax = tMax := by
  unfold cappedTime
  simp [hle]

theorem conjunctive_transfer_implies_pooled_two_regimes
    (s₁ s₂ h₁ h₂ m : Rat)
    (hr₁ : h₁ - m ≤ s₁) (hr₂ : h₂ - m ≤ s₂) :
    (h₁ + h₂) / 2 - m ≤ (s₁ + s₂) / 2 := by
  grind

theorem pooled_transfer_does_not_imply_conjunctive :
    ∃ (s₁ s₂ h₁ h₂ m : Rat),
      0 < m ∧
      (h₁ + h₂) / 2 - m ≤ (s₁ + s₂) / 2 ∧
      ¬ (h₂ - m ≤ s₂) := by
  exact ⟨1, 0, 1 / 2, 1 / 2, 1 / 10, by grind, by grind, by grind⟩

structure InternalArm where
  isBayesian            : Bool
  reachesTransfer       : Bool
  cost                  : Rat
  blockEquivInterval    : Interval
  collisionResidual     : Rat
  realiserIntervMatches : Bool

structure PortfolioStudy where
  marginDelta               : Rat
  marginPos                 : 0 < marginDelta
  collisionMargin           : Rat
  collisionMarginPos        : 0 < collisionMargin
  couplingArmValid          : Bool
  couplingReachesTransfer   : Bool
  couplingCost              : Rat
  couplingIntervMatches     : Bool
  internalArms              : List InternalArm

def CouplingDefeat (st : PortfolioStudy) : Prop :=
  ∃ arm ∈ st.internalArms,
    arm.reachesTransfer = true ∧
    arm.cost ≤ st.couplingCost ∧
    BlockEquiv arm.blockEquivInterval st.marginDelta ∧
    arm.collisionResidual ≤ st.collisionMargin ∧
    arm.realiserIntervMatches = true

def CouplingSupport (st : PortfolioStudy) : Prop :=
  st.couplingArmValid = true ∧
  st.couplingReachesTransfer = true ∧
  st.couplingIntervMatches = true ∧
  (∃ arm ∈ st.internalArms, arm.reachesTransfer = true) ∧
  (∀ arm ∈ st.internalArms,
    (arm.reachesTransfer = true → st.couplingCost < arm.cost) ∧
    AddedPower arm.blockEquivInterval st.marginDelta ∧
    st.collisionMargin < arm.collisionResidual)

theorem coupling_support_defeat_disjoint (st : PortfolioStudy) :
    ¬ (CouplingSupport st ∧ CouplingDefeat st) := by
  rintro ⟨⟨_, _, _, _, hall⟩, ⟨arm, hmem, htr, hcost, _, _, _⟩⟩
  have hlt := (hall arm hmem).1 htr
  grind

theorem coupling_support_satisfiable : ∃ st : PortfolioStudy, CouplingSupport st := by
  let arm : InternalArm := {
    isBayesian := true
    reachesTransfer := true
    cost := 10
    blockEquivInterval := ⟨1, 2, by grind⟩
    collisionResidual := 1
    realiserIntervMatches := false
  }
  refine ⟨{
    marginDelta := 1 / 2
    marginPos := by grind
    collisionMargin := 1 / 2
    collisionMarginPos := by grind
    couplingArmValid := true
    couplingReachesTransfer := true
    couplingCost := 5
    couplingIntervMatches := true
    internalArms := [arm]
  }, ?_⟩
  refine ⟨rfl, rfl, rfl, ⟨arm, by simp, rfl⟩, ?_⟩
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  subst ha
  exact ⟨fun _ => by grind, by unfold AddedPower; grind, by grind⟩

theorem coupling_defeat_by_bayesian_satisfiable :
    ∃ st : PortfolioStudy, CouplingDefeat st ∧
      ∃ arm ∈ st.internalArms, arm.isBayesian = true ∧ arm.reachesTransfer = true := by
  let arm : InternalArm := {
    isBayesian := true
    reachesTransfer := true
    cost := 4
    blockEquivInterval := ⟨0, 1 / 4, by grind⟩
    collisionResidual := 1 / 4
    realiserIntervMatches := true
  }
  refine ⟨{
    marginDelta := 1 / 2
    marginPos := by grind
    collisionMargin := 1 / 2
    collisionMarginPos := by grind
    couplingArmValid := true
    couplingReachesTransfer := true
    couplingCost := 5
    couplingIntervMatches := false
    internalArms := [arm]
  }, ⟨arm, by simp, rfl, by grind, by unfold BlockEquiv; grind, by grind, rfl⟩,
     ⟨arm, by simp, rfl, rfl⟩⟩

theorem non_bayesian_defeat_does_not_entail_bayesian_mechanism :
    ∃ st : PortfolioStudy,
      CouplingDefeat st ∧
      (∀ arm ∈ st.internalArms, arm.isBayesian = false) := by
  let arm : InternalArm := {
    isBayesian := false
    reachesTransfer := true
    cost := 4
    blockEquivInterval := ⟨0, 1 / 4, by grind⟩
    collisionResidual := 1 / 4
    realiserIntervMatches := true
  }
  refine ⟨{
    marginDelta := 1 / 2
    marginPos := by grind
    collisionMargin := 1 / 2
    collisionMarginPos := by grind
    couplingArmValid := true
    couplingReachesTransfer := true
    couplingCost := 5
    couplingIntervMatches := false
    internalArms := [arm]
  }, ⟨arm, by simp, rfl, by grind, by unfold BlockEquiv; grind, by grind, rfl⟩,
     by intro a ha; simp at ha; subst ha; rfl⟩

theorem no_internal_transfer_is_non_adjudicating (st : PortfolioStudy)
    (hnone : ∀ arm ∈ st.internalArms, arm.reachesTransfer = false) :
    ¬ CouplingSupport st ∧ ¬ CouplingDefeat st := by
  constructor
  · rintro ⟨_, _, _, ⟨arm, hmem, htr⟩, _⟩
    have hf := hnone arm hmem
    rw [hf] at htr
    cases htr
  · rintro ⟨arm, hmem, htr, _, _, _, _⟩
    have hf := hnone arm hmem
    rw [hf] at htr
    cases htr

theorem shared_prediction_cannot_discriminate {Mapping Interv Outcome : Type u}
    (pred : Mapping → Interv → Outcome) (m₁ m₂ : Mapping) (u : Interv)
    (hsame : pred m₁ u = pred m₂ u) (observed : Outcome) :
    (observed = pred m₁ u) ↔ (observed = pred m₂ u) := by
  rw [hsame]

theorem single_mapping_failure_leaves_family_open {M : Type u}
    (Family : M → Prop) (Adequate : M → Prop)
    (m₀ m₁ : M) (_hf₀ : Family m₀) (hf₁ : Family m₁)
    (hfail : ¬ Adequate m₀) (hpass : Adequate m₁) :
    (m₁ ≠ m₀) ∧ (∃ m, Family m ∧ Adequate m) := by
  refine ⟨?_, ⟨m₁, hf₁, hpass⟩⟩
  intro heq
  exact hfail (heq ▸ hpass)

structure PerfCost where
  perf : Rat
  cost : Rat

def ParetoDominates (a b : PerfCost) : Prop :=
  b.perf ≤ a.perf ∧ a.cost ≤ b.cost ∧ (b.perf < a.perf ∨ a.cost < b.cost)

theorem pareto_dominates_irrefl (a : PerfCost) : ¬ ParetoDominates a a := by
  intro ⟨_, _, h⟩
  rcases h with h1 | h2 <;> grind

theorem pareto_dominates_trans (a b c : PerfCost)
    (hab : ParetoDominates a b) (hbc : ParetoDominates b c) :
    ParetoDominates a c := by
  rcases hab with ⟨hp1, hc1, hst1⟩
  rcases hbc with ⟨hp2, hc2, hst2⟩
  refine ⟨by grind, by grind, ?_⟩
  rcases hst1 with h | h
  · left; grind
  · right; grind

theorem causal_residual_refutes_fixed_mapping_but_growth_can_capture :
    let obsTrans : (Bool × Bool) → Bool → Bool := fun sr u => if u then sr.2 else sr.1
    let fixedMap : (Bool × Bool) → Bool := Prod.fst
    let grownMap : (Bool × Bool) → (Bool × Bool) := id
    ¬ CausallyAdequate fixedMap obsTrans (Tolerance.exact Bool) ∧
    CausallyAdequate grownMap obsTrans (Tolerance.exact Bool) := by
  constructor
  · apply collision_refutes_adequacy
    exact ⟨(false, false), (false, true), true, rfl, by simp [Tolerance.exact]⟩
  · intro h₁ h₂ u heq
    simp only [id_eq] at heq
    simp [Tolerance.exact, heq]

theorem conant_ashby_quotient_factorization {D C R : Type u}
    (equiv : D → C) (reg : D → R)
    (hker : ∀ d₁ d₂, reg d₁ = reg d₂ ↔ equiv d₁ = equiv d₂)
    (hsurj : ∀ c : C, ∃ d : D, equiv d = c) :
    ∃ (model : C → R), (∀ d, reg d = model (equiv d)) ∧ (∀ c₁ c₂, model c₁ = model c₂ → c₁ = c₂) := by
  refine ⟨fun c => reg (Classical.choose (hsurj c)), ?_, ?_⟩
  · intro d
    have hrep : equiv (Classical.choose (hsurj (equiv d))) = equiv d :=
      Classical.choose_spec (hsurj (equiv d))
    exact (hker d (Classical.choose (hsurj (equiv d)))).mpr hrep.symm
  · intro c₁ c₂ hmod
    have h1 : equiv (Classical.choose (hsurj c₁)) = c₁ := Classical.choose_spec (hsurj c₁)
    have h2 : equiv (Classical.choose (hsurj c₂)) = c₂ := Classical.choose_spec (hsurj c₂)
    have heq := (hker _ _).mp hmod
    rw [← h1, ← h2, heq]

end BeyondBayesian

-- Dependency audit of every proved theorem (must use only propext, Classical.choice, Quot.sound)
#print axioms BeyondBayesian.collision_refutes_adequacy
#print axioms BeyondBayesian.refinement_preserves_adequacy
#print axioms BeyondBayesian.adequate_mapping_separates_collision
#print axioms BeyondBayesian.adequate_mapping_cannot_factor_through_failed_quotient
#print axioms BeyondBayesian.richer_refinement_can_restore_adequacy
#print axioms BeyondBayesian.behavioral_fit_does_not_entail_realisation
#print axioms BeyondBayesian.reachable_contains_init
#print axioms BeyondBayesian.reachable_closed_under_T
#print axioms BeyondBayesian.iter_subset_of_closed
#print axioms BeyondBayesian.reachable_is_least_closed
#print axioms BeyondBayesian.reachable_unique
#print axioms BeyondBayesian.growing_representation_unbounded_in_fixed_closure
#print axioms BeyondBayesian.closure_holds_for_all_model_kinds
#print axioms BeyondBayesian.projection_underdetermines_mechanism
#print axioms BeyondBayesian.cue_combination_observational_equivalence
#print axioms BeyondBayesian.cue_combination_separates_under_reliability_shift
#print axioms BeyondBayesian.prior_individuation_underdetermined
#print axioms BeyondBayesian.markov_blanket_does_not_fix_internal_mechanism
#print axioms BeyondBayesian.clocked_window_implies_adequacy
#print axioms BeyondBayesian.coarse_single_valued_forecast_fails
#print axioms BeyondBayesian.coarse_probabilistic_forecast_exists
#print axioms BeyondBayesian.phase_grain_separates_windowed_and_enriched
#print axioms BeyondBayesian.fin_injective_le
#print axioms BeyondBayesian.ashby_requisite_variety_exact
#print axioms BeyondBayesian.ashby_requisite_variety_with_tolerance
#print axioms BeyondBayesian.conant_ashby_location_neutrality
#print axioms BeyondBayesian.equivalence_trichotomy
#print axioms BeyondBayesian.individual_equiv_does_not_imply_block_equiv
#print axioms BeyondBayesian.downstream_refresh_screening_fails_collision
#print axioms BeyondBayesian.task_constitutive_severance_non_discriminating
#print axioms BeyondBayesian.capped_time_prevents_fast_failure_gaming
#print axioms BeyondBayesian.conjunctive_transfer_implies_pooled_two_regimes
#print axioms BeyondBayesian.pooled_transfer_does_not_imply_conjunctive
#print axioms BeyondBayesian.coupling_support_defeat_disjoint
#print axioms BeyondBayesian.coupling_support_satisfiable
#print axioms BeyondBayesian.coupling_defeat_by_bayesian_satisfiable
#print axioms BeyondBayesian.non_bayesian_defeat_does_not_entail_bayesian_mechanism
#print axioms BeyondBayesian.no_internal_transfer_is_non_adjudicating
#print axioms BeyondBayesian.shared_prediction_cannot_discriminate
#print axioms BeyondBayesian.single_mapping_failure_leaves_family_open
#print axioms BeyondBayesian.pareto_dominates_irrefl
#print axioms BeyondBayesian.pareto_dominates_trans
#print axioms BeyondBayesian.causal_residual_refutes_fixed_mapping_but_growth_can_capture
#print axioms BeyondBayesian.conant_ashby_quotient_factorization
