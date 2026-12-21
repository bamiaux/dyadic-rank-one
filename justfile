# List the available development commands.
default:
    @just --list

# Fetch the Mathlib build cache.
setup:
    lake exe cache get

# Build the complete Lean library.
build:
    lake build

# Build one named Lean module.
check MODULE:
    lake build +{{MODULE}}:olean

# Compile the standalone Typst article.
paper:
    typst compile paper/main.typ

# Compile the Palomar Challenge.
challenge:
    lake build Dyadic.RankOne.QueryComplexity
    lake build Dyadic.RankOne.CoupledNewton
    lake build Dyadic.RankOne.Constructive
    lake build Dyadic.RankOne.RootFree
    mkdir -p .lake/build/lib/lean
    lake env lean -o .lake/build/lib/lean/Challenge.olean Challenge.lean
    lake env lean -DwarningAsError=true -o .lake/build/lib/lean/Solution.olean Solution.lean

# Compare the proved declarations with the statement-only Challenge and replay them independently.
comparator:
    lake comparator --paranoid --config comparator.json

# Exhaustive CTZ execution comparison at small widths.
ctz-check:
    lake env lean -DwarningAsError=true scripts/ctz_exhaustive.lean

# Check triangular visitation order and charged OR aggregation.
triangle-check:
    lake env lean -DwarningAsError=true scripts/triangle_regression.lean

# Check composed global content execution at edge widths and valuations.
content-check:
    lake env lean -DwarningAsError=true scripts/global_content_regression.lean

# Check diagonal content and first-pivot executions at widths and boundaries.
diagonal-check:
    lake env lean -DwarningAsError=true scripts/diagonal_regression.lean

# Check on-demand candidate evaluation, triangular verification and output.
candidate-check:
    lake env lean -DwarningAsError=true scripts/candidate_execution_regression.lean

# Check parameter selection, zero dispatch and end-to-end rank-one execution.
parameter-check:
    lake env lean -DwarningAsError=true scripts/parameter_execution_regression.lean

# Check the root-free source decision against the mathematical specification.
root-free-check:
    lake env lean -DwarningAsError=true scripts/root_free_regression.lean

# Check the independent root-free RAM decision and its exhaustive oracle cases.
ram-root-free-check:
    lake env lean -DwarningAsError=true scripts/ram_root_free_regression.lean

# Exhaustively compare the independent RAM with the arithmetic oracle at two widths.
ram-root-free-exhaustive-check:
    DYADIC_ROOT_FREE_SLOW=1 lake env lean -DwarningAsError=true scripts/ram_root_free_regression.lean

# Audit root-free RAM cell and loop contracts independently.
ram-root-free-audit:
    lake env lean -DwarningAsError=true scripts/ram_root_free_cells_audit.lean
    lake env lean -DwarningAsError=true scripts/ram_root_free_loops_audit.lean

# Check the isolated structural trial, which is not imported by the solver API.
ram-struct-trial-check:
    mkdir -p .lake/build/lib/lean/Dyadic/RankOne
    lake env lean -DwarningAsError=true -o .lake/build/lib/lean/Dyadic/RankOne/RamStructTrial.olean -i .lake/build/lib/lean/Dyadic/RankOne/RamStructTrial.ilean Dyadic/RankOne/RamStructTrial.lean
    lake env lean -DwarningAsError=true scripts/ram_struct_trial.lean

# Compile the same 111 RAM guards natively. The first run builds native dependencies.
# Keep the four generic evaluator proofs in Lean, as in ram-check.
ram-check-native:
    python3 scripts/ram_native.py
    lake exe ramRegression
    lake env lean -DwarningAsError=true scripts/ram_eval_generic_regression.lean

# Check the concrete word-RAM content program, addressing and fault handling.
ram-check:
    lake env lean -DwarningAsError=true scripts/ram_execution_regression.lean
    lake env lean -DwarningAsError=true scripts/ram_eval_generic_regression.lean
    lake env lean -DwarningAsError=true scripts/ram_solver_regression.lean
    lake env lean -DwarningAsError=true scripts/ram_solver_reject_regression.lean

# Compile the exact classifier contract module.
classifier-contracts: challenge
    lake env lean -DwarningAsError=true Dyadic/RankOne/ClassifierContracts.lean

# Compare small executable decisions and witnesses with exhaustive factor enumeration.
constructive-check:
    lake env lean -DwarningAsError=true scripts/constructive_exhaustive.lean

# Print transitive axioms for completed Rank-One proofs.
axiom-audit: challenge
    lake env lean -DwarningAsError=true AxiomAudit.lean

# Validate Palomar metadata, the declared licence, and the Challenge/Solution surface.
formalization:
    ruby scripts/palomar_sources_regression.rb
    ruby scripts/check_formalization.rb

# Check source layout against the pinned Palomar preflight rules.
palomar-layout-check:
    ruby scripts/palomar_layout_regression.rb
    ruby scripts/palomar_layout_preflight.rb

# Run repository hygiene checks.
prek:
    prek run --all-files

# Run the local builds, mathematical audits, independent kernels, and article check.
verify: prek
    just palomar-layout-check
    lake build
    just constructive-check
    just ctz-check
    just triangle-check
    just content-check
    just diagonal-check
    just candidate-check
    just parameter-check
    just root-free-check
    just ram-root-free-check
    just ram-root-free-audit
    just ram-check
    just classifier-contracts
    just formalization
    just comparator
    just axiom-audit
    typst compile paper/main.typ

# Remove Lean build products.
clean:
    lake clean
