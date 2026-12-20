#include <fstream>
#include <iostream>
#include <queue>
#include <stack>
#include <string>
#include <vector>
#include <cmath>
#include <algorithm>


using std::queue;
using std::stack;
using std::string;
using std::vector;


struct callStackTuple {
    int id;
    char status;
};

struct variable {
    int id;
    vector<int> posOccurences;
    vector<int> negOccurences;
    int value = -1;
};
 
struct clause {
    int id;
    int sat = 0;
    vector<int> vars;
    vector<int> active;
};

void clear(queue<int> &q) {
   queue<int> empty;
   std::swap(q, empty);
}

inline void removeValue(vector<int> &vector, int value) {
    for(size_t i = 0; i < vector.size(); ++i) {
       if(vector[i] == value) {
        vector[i] = vector.back();
        vector.pop_back();
        return;
       }
    }
}

inline bool contains(const vector<int> &v, int n) {
    for(int i : v) {
        if(i == n) {
            return true;
        }
    }
    return false;
}

bool setOne(vector<variable> &variables, vector<clause> &clauses, queue<int> &propagationQueue, int id) {
    variable &v = variables[id];
    v.value = 1;
    for(int cId : v.posOccurences) {
        clause &c = clauses[cId];
        if (c.sat == 0) {
            c.sat = id;
        }
    }
    for (int cId : v.negOccurences) {
        clause &c = clauses[cId];
        if (c.sat == 0) {
            removeValue(c.active, -id);
            if (c.active.size() == 1) {
                propagationQueue.push(cId);
            } else if (c.active.empty()) {
                return true;
            }
        }
    }
    return false;
}

bool setZero(vector<variable> &variables, vector<clause> &clauses, queue<int> &propagationQueue, int id) {
    variable &v = variables[id];
    v.value = 0;
    for(int cId : v.negOccurences) {
        clause &c = clauses[cId];
        if (c.sat == 0) {
            c.sat = id;
        }
    }
    for (int cId : v.posOccurences) {
        clause &c = clauses[cId];
        if (c.sat == 0) {
            removeValue(c.active, id);
            if (c.active.size() == 1) {
                propagationQueue.push(cId);
            } else if (c.active.empty()) {
                return true;
            }
        }
    }
    return false;
}

void unsetVariableValue(vector<variable> &variables, vector<clause> &clauses, int id) {
    variable &v = variables[id];
    int value = v.value;
    v.value = -1;
     if (value == 1) {
        for (int cId : v.posOccurences) {
            if (clauses[cId].sat == id) {
                clauses[cId].sat = 0;
            }
        }
        for (int cId : v.negOccurences) {
            clause &c = clauses[cId];
            if (c.sat == 0 && !contains(c.active, -id)) {
                c.active.push_back(-id);
            }
        } 
    } else if (value == 0) {
        for (int cId : v.negOccurences) {
            if (clauses[cId].sat == id) clauses[cId].sat = 0;
        }
        for (int cId : v.posOccurences) {
            clause &c = clauses[cId];
            if (c.sat == 0 && !contains(c.active, id)) {
                c.active.push_back(id);
            }
        }
    }
}


bool unitPropergate(vector<clause> &clauses, vector<variable> &variables, stack<callStackTuple> &callStack, queue<int> &propergationQueue) {
    while(!propergationQueue.empty()) {
            int cId = propergationQueue.front();
            propergationQueue.pop();
            clause c = clauses[cId];
            if (c.sat != 0 || c.active.empty()) {
              continue;
            }
            int var = c.active[0];
            int id = std::abs(var);
            if(variables[id].value != -1) {
                continue;
            }
            callStackTuple t = {id, 'f'};
            callStack.push(t);
            bool conflict;
            if (var > 0) {
                conflict = setOne(variables, clauses, propergationQueue, id);
            } else {
                conflict = setZero(variables, clauses, propergationQueue, id);
            }
            
            if (conflict) {
                clear(propergationQueue);
                return true;
            }
       }
    return false;
}

bool backtrack(vector<clause> &clauses, vector<variable> &variables, stack<callStackTuple> &callStack, queue<int> &propagationQueue) {
    while(true) {
        while(!callStack.empty() && callStack.top().status == 'f') {
            callStackTuple t = callStack.top(); 
            // std::cout << "Backtracking variable " << t.id << " with status 'f'." << std::endl;
            unsetVariableValue(variables, clauses, t.id);
            callStack.pop();
        } 
        if (callStack.empty()) {
            return false; 
            // std::cout << "Exhausted all branches -> UNSAT" << std::endl;
        }
        int id = callStack.top().id;
        // std::cout << "Backtracking variable " << id << " with status 'b'." << std::endl;
        unsetVariableValue(variables, clauses, id);
        callStack.pop();
        clear(propagationQueue);
        // std::cout << "Pushing variable " << id << " with status 'f' to call stack." << std::end
        callStackTuple t2 = {id, 'f'};
        callStack.push(t2);
        // std::cout << "Variable " << v.id << " is now assigned the value 0." << std::endl;
        bool conflict = setZero(variables, clauses, propagationQueue, id);
        if(!conflict) {
            conflict = unitPropergate(clauses, variables, callStack, propagationQueue);
        }
        if(!conflict) {
            return true;
        }
    }
}

bool tryAssign(vector<clause> &clauses, vector<variable> &variables, stack<callStackTuple> &callStack, queue<int> &propagationQueue) {
    for (size_t i = 1; i < clauses.size(); ++i) {
        // std::cout << "Setting first unassigned Variable in first unsatisfied Clause to 1" << std::endl;
        if (clauses[i].sat == 0 && !clauses[i].active.empty()) {
            int id = std::abs(clauses[i].active[0]);
            callStackTuple t = {id, 'b'};
            callStack.push(t);
            bool conflict = setOne(variables, clauses, propagationQueue, id);
            // std::cout << "Variable " << v.id << " is now assigned the value 1." << std::endl;
            return conflict;
        }
    }
    return false;
  
}

string dpll(vector<clause> &clauses, vector<variable> &variables, stack<callStackTuple> &callStack) {
    queue<int> propergationQueue;
    // std::cout << "Starting DPLL algorithm." << std::endl;
    for(size_t i = 1; i < clauses.size(); ++i) {
        if (clauses[i].sat == 0 && clauses[i].active.size() == 1) {
            propergationQueue.push(i);
        } else if (clauses[i].sat == 0 && clauses[i].active.empty()) {
            return "UNSAT"; 
            //std::cout << "Empty clause in input." << std::endl;
        }
        
    }
    if(unitPropergate(clauses, variables, callStack, propergationQueue)) {
        return "UNSAT";
         //std::cout << "Contradictory Unit Clauses in input." << std::endl;
    }
    
    
    while(true) {
        bool satisfiable = true;
        for (size_t i = 1; i < clauses.size(); ++i) {
            clause c = clauses[i];
            if (c.sat == 0) {
                satisfiable = false;
                break;
            }
        }
        if (satisfiable) {
            return "SAT";
        }
        // std::cout << "Trying to assign a variable." << std::endl;
        bool conflict = tryAssign(clauses, variables, callStack, propergationQueue);
        if (!conflict) {
            // std::cout << "Unit propagating clauses." << std::endl;
            conflict = unitPropergate(clauses, variables, callStack, propergationQueue);
        }
        if (conflict) {
            // std::cout << "Found an unsatisfied clause with no active variables. Backtracking." << std::endl;
            bool sat = backtrack(clauses, variables, callStack, propergationQueue);
            if (!sat) {
                return "UNSAT";
            }
      
        }
        //for (variable v : variables) {
            // std::cout << "Variable " << v.id << ": value = " << v.value << std::endl;
        //}
        //for (clause c : clauses) {
            // std::cout << "Clause " << c.id << ": sat = " << c.sat << ", active = ";
            //for (int v : c.active) {
                // std::cout << v << " ";
            //}
            // std::cout << std::endl;
        //}
    }
}


int main(int argc, char *argv[]) {
   
    if (argc < 2) {
        std::cout << "Please provide a CNF file as an argument." << std::endl;
        return 1;
    }
    std::ifstream cnf(argv[1]);
    if (!cnf.is_open()) {
        std::cout << "Could not open the file: " << argv[1] << std::endl;
        return 1;
    }
    string token;
    int clauseCount = 0;
    int variableCount = 0;
    while(cnf >> token) {
        if (token == "c") {
            std::getline(cnf, token);
        } else if (token == "p") {
            string format;
            cnf >> format >> variableCount >> clauseCount;
            break;
        }
    }
    vector<variable> variables(variableCount + 1);
    for (int i = 1; i <= variableCount; ++i) {
        variables[i].id = i;
        variables[i].value = -1;
    }
    vector<clause> clauses(clauseCount + 1);
    for (int i = 1; i <= clauseCount; ++i) {
        clauses[i].id = i;
        clauses[i].sat = 0;
        int lit;
        while(cnf >> lit && lit != 0) {
            clauses[i].vars.push_back(lit);
            clauses[i].active.push_back(lit);
            int vId = std::abs(lit);
            if (lit > 0) {
                variables[vId].posOccurences.push_back(i);
            } else {
                variables[vId].negOccurences.push_back(i);
            }
        }
    }
    stack<callStackTuple> callStack;
    string result = dpll(clauses, variables, callStack);
    if (result == "UNSAT") {
        std::cout << "UNSAT" << std::endl;
    } else {
        std::cout << "SAT" << '\n';
        for (int i = 1; i <= variableCount; ++i) {
            int assignment;
            variable v = variables[i];
            if (v.value == 0) {
                assignment = -i;
            } else {
                assignment = i;
            }
            std::cout << assignment << " ";
        }
         std::cout << std::endl;
    }
    return 0;  
}















